module
public import Schur.LocalSplitAllPathsNewton
public import Schur.LocalSplitAllPathsRank
public import Schur.LocalSplitAllPathsNontrivial
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem split_entry_all_paths {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hb : 2 ≤ b) (hm : 1 ≤ p.m) (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*p.m+1 < 2^b) (hell : 1 ≤ p.ell) (hem : p.ell ≤ p.width)
    (hwb : p.width ≤ b) (hJ : 1 ≤ p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (hpc : s.pc=0) (h : SplitInputs s b p used) (storage : StorageInvariant s)
    (hsep : p.input+2*p.m*p.m ≤ p.work) (hBasis : p.basis+2*p.m*p.m ≤ p.work)
    (hused : used ≤ p.cap)
    (hcap : ∀r,r ≤ p.m → used+p.m*r ≤ p.cap → s.usedBits+2*p.width*(p.m*r) ≤ cap) :
    ∃steps ≤ (p.count+2)*32768*(p.m+1)^3+1024*(p.m+1)^2*(p.width+p.terms+1),
      SplitAllPathsReturn s (runFrom splitProgram A tape s steps) b p used := by
  let C:=factorMemoryMatrix p.m s.memory p.input
  obtain ⟨cn,hcn,cv,vpc,vflag,vbits,sv,voutside⟩:=split_newton_stage_all_paths A tape s b p used C
    hb hm hsmall hpc h storage rfl hsep
  let v:=runFrom splitProgram A tape s cn
  have before (a : ℕ) (ha : a < p.work ∨ envelope p.work p.m ≤ a) : v.memory a=s.memory a:=
    voutside a (newton_memory_outside p.work p.m a ha)
  by_cases newtonOk : v.naturals 108=0
  · obtain ⟨cp,hcp,result⟩:=projector_rank_all_paths A tape v b p used cv hb hdecode vpc newtonOk sv
    let q:=runFrom splitProgram A tape v cp
    rcases result with ⟨terminal,exception⟩|ready
    · have noNormal : q.naturals 134=0 → v.naturals 132 ≤ p.m:=by
        intro impossible
        have failed : q.naturals 134=1:=exception
        omega
      have full:=split_late_to_all_paths v q b p used hused terminal noNormal
      refine ⟨cn+cp,?_,?_⟩
      · have L : 1 ≤ p.width+p.terms+1:=by omega
        nlinarith only [hcn,hcp,hm,L]
      · rw [Operational.runFrom_add]
        exact SplitAllPathsReturn.prepend s v q b p used full vbits (fun a _ ha=>before a ha)
    · let r:=q.naturals 132
      have hr : r ≤ p.m:=ready.rank
      have qbits : q.usedBits=s.usedBits:=ready.bits.trans vbits
      have qmem (a : ℕ) (ha : a < p.work ∨ envelope p.work p.m ≤ a) : q.memory a=s.memory a:=
        (ready.memory a ha).trans (before a ha)
      by_cases trivial : r=0 ∨ r=p.m
      · obtain ⟨ct,hct,tpc,ts,tp,tbits,tmem,tr,ti,tf,te⟩:=split_trivial_rank_return A tape q b p used r
          ready.pc ready.context rfl trivial
        let t:=runFrom splitProgram A tape q ct
        have execution : runFrom splitProgram A tape s (cn+(cp+ct))=t:=by
          rw [Operational.runFrom_add,Operational.runFrom_add]
        refine ⟨cn+(cp+ct),?_,?_⟩
        · have L : 1 ≤ p.width+p.terms+1:=by omega
          nlinarith only [hcn,hcp,hct,hm,L]
        · rw [execution]
          refine ⟨tpc,ts,tp,?_,Or.inl tf,Or.inr ti,?_,?_,?_,?_⟩
          · rw [tbits,qbits];omega
          · intro _;rw [tr];exact hr
          · rw [te];exact ⟨le_rfl,hused⟩
          · exact runFrom_storageInvariant _ A tape q ready.storage ct
          · intro a _ ha;exact (congrFun tmem a).trans (qmem a ha)
      · have nonzero : r≠0:=fun hz=>trivial (Or.inl hz)
        have nonfull : r≠p.m:=fun hz=>trivial (Or.inr hz)
        have localCap : used+p.m*r ≤ p.cap → q.usedBits+2*p.width*(p.m*r) ≤ cap:=by
          rw [qbits];exact hcap r hr
        obtain ⟨ct,hct,full⟩:=split_nontrivial_all_paths A tape q b p used ready.context hr nonzero nonfull
          hb hm hsmall hell hem hwb hJ hscaled ready.pc rfl hused localCap hBasis ready.storage
        have countBound:=Nat.mul_le_mul_left p.m hr
        have costBound:=Nat.mul_le_mul_right (p.width+p.terms+1) (Nat.mul_le_mul_left 512 countBound)
        refine ⟨cn+(cp+ct),?_,?_⟩
        · have L : 1 ≤ p.width+p.terms+1:=by omega
          nlinarith only [hcn,hcp,hct,costBound,hm,L]
        · rw [Operational.runFrom_add,Operational.runFrom_add]
          exact SplitAllPathsReturn.prepend s q _ b p used full qbits (fun a _ ha=>qmem a ha)
  · have finish:=split_guard_rejected_steps A tape v .newton vpc cv.status cv.zero newtonOk
    have terminal:=split_rejected_late_return A tape v .newton b p used cv sv vpc newtonOk
    have exception : (splitRejected v).naturals 134=1:=by simp [splitRejected]
    have full:=split_late_to_all_paths v (splitRejected v) b p used hused terminal (by intro impossible;omega)
    refine ⟨cn+3,?_,?_⟩
    · have L : 1 ≤ p.width+p.terms+1:=by omega
      nlinarith only [hcn,hm,L]
    · rw [Operational.runFrom_add,finish]
      exact SplitAllPathsReturn.prepend s v _ b p used full vbits (fun a _ ha=>before a ha)

end SchurFormal.LocalSplitVM
