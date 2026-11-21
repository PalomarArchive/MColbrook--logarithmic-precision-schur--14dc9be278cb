module
public import Schur.CheckedNewtonInitialGuard
public import Schur.CheckedNewtonScanBoundedCall
public import Schur.CheckedNewtonNaturalControl
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
theorem initial_guard_return_bounded {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hb : 2 ≤ b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hr : s.naturals 98=rbase) (hu : s.naturals 99=ubase)
    (hx : s.naturals 100=xbase) (hw : s.naturals 101=scratch) (hN : s.naturals 102=N)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4)
    (hmem : ∀i j,memoryComplex s.memory ybase m i.val j.val=C i j)
    (storage : StorageInvariant s)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hYcap : ybase+2*m*m+1≤M) :
    ∃steps,steps ≤ 12*m*m+21 ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (runFrom newtonProgram A tape s steps).precision=s.precision ∧
      (runFrom newtonProgram A tape s steps).usedBits=s.usedBits ∧
      (if matrixMagnitudeSafe R C then
        NewtonReady (runFrom newtonProgram A tape s steps) b m ybase rbase ubase xbase scratch N R 0
       else
        (runFrom newtonProgram A tape s steps).pc=2499 ∧
        (runFrom newtonProgram A tape s steps).status=.running ∧
        (runFrom newtonProgram A tape s steps).naturals 108=1) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀t,t≤steps→∀r,(runFrom newtonProgram A tape s t).naturals r≤M^(2^64)) := by
  let u := initialized s b
  have hinit := initialize_steps A tape s b hpc hs hp
  have cu := initialized_context s b m ybase rbase ubase xbase scratch N R hb hs hp hm hy hr hu hx hw hN hlo hhi
  have inputs := initialized_scan_inputs s b m ybase R hm hy hlo hhi
  let e := initialScanEmbedding
  have hLowR : ∀i,(e.reals i).val < 32 := by
    intro i
    change 0+i.val < 32
    have hi : i.val < 3 := i.isLt
    omega
  have hLowN : ∀i,(e.naturals i).val < 96 := by
    intro i
    change 0+i.val < 96
    have hi : i.val < 10 := i.isLt
    omega
  have uNat:=initialized_natural_reset s b m M hM hNat hm (by omega)
  obtain ⟨steps,hsteps,frame,hret,hflag,hMemory,endNat,callThrough⟩ := scan_call_bounded e (fun _ h=>h) hLowR hLowN A tape u
    ybase R C rfl cu.status inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1 hmem M uNat hYcap
  let t := runFrom newtonProgram A tape u steps
  have ct : NewtonContext t b m ybase rbase ubase xbase scratch N R :=
    context_call u t b m ybase rbase ubase xbase scratch N R cu frame
  have counter : t.naturals 103=0 := (frame.naturals 103 (by decide)).trans inputs.2.2.2.2
  have flag : t.naturals 9=(if matrixMagnitudeSafe R C then 0 else 1) := hflag
  have hToT : runFrom newtonProgram A tape s (13+steps)=t := by
    rw [SchurFormal.Operational.runFrom_add,hinit]
  have toTThrough:=prefix_naturals_append A tape s u 13 steps (M^(2^64)) hinit
    (newton_fixed_prefix A tape s M 13 hM hNat (by decide))
    (fun t ht r=>(callThrough t ht r).trans (Nat.le_self_pow (by decide) M))
  by_cases hSafe : matrixMagnitudeSafe R C
  · have accepted := initial_guard_accepted A tape t hret frame.status ct.zero (by simpa [hSafe] using flag)
    have hRun : runFrom newtonProgram A tape s (13+steps+2)={t with pc:=14} := by
      rw [SchurFormal.Operational.runFrom_add,hToT,accepted]
    have endStorage : StorageInvariant ({t with pc:=14}) := by
      rw [←hRun]
      exact runFrom_storageInvariant newtonProgram A tape s storage _
    refine ⟨13+steps+2,by omega,?_⟩
    rw [hRun]
    refine ⟨hMemory,frame.precision,frame.bits,?_,endNat,?_⟩
    · simp only [hSafe,ite_true]
      exact ⟨context_pc t 14 b m ybase rbase ubase xbase scratch N R ct,endStorage,rfl,counter⟩
    · exact prefix_naturals_append A tape s t (13+steps) 2 (M^(2^64)) hToT toTThrough
        (newton_fixed_prefix A tape t M 2 hM endNat (by decide))
  · have hNonzero : t.naturals 9 ≠ 0 := by rw [flag];simp [hSafe]
    have hReject := initial_guard_rejected A tape t hret frame.status ct.zero hNonzero
    have hRun : runFrom newtonProgram A tape s (13+steps+3)=rejected t := by
      rw [SchurFormal.Operational.runFrom_add,hToT,hReject]
    refine ⟨13+steps+3,by omega,?_⟩
    rw [hRun]
    refine ⟨hMemory,frame.precision,frame.bits,?_,rejected_natural_reset t M (by omega) endNat,?_⟩
    · simp [hSafe,rejected,ct.status]
    · exact prefix_naturals_append A tape s t (13+steps) 3 (M^(2^64)) hToT toTThrough
        (newton_fixed_prefix A tape t M 3 hM endNat (by decide))

#print axioms initial_guard_return_bounded
end SchurFormal.CheckedNewtonVM
