module
public import Schur.LocalSplitRangeProductBounds
public import Schur.LocalSplitRangeAdjointAllBounds
public import Schur.LocalSplitRangeFactorBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem range_suffix_all_paths_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2 ≤ b) (hm : 1 ≤ p.m)
    (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hpc : s.pc=3782) (hflag : s.naturals 9=0)
    (P O : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hO : factorMemoryMatrix p.m s.memory (rangeO p.work p.m)=O)
    (hsep : p.basis+2*p.m*p.m ≤ p.work) (storage : StorageInvariant s)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    ∃steps ≤ 16384*(p.m+1)^3,
      SplitLateReturn s (runFrom splitProgram A tape s steps) b p used ∧
      (∀r,(runFrom splitProgram A tape s steps).naturals r ≤ M) ∧
      (∀u,u ≤ steps → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  by_cases safe : matrixMagnitudeSafe p.R (roundedMatrixMul b P O)
  · obtain ⟨cq,hcq,fq,qpc,qflag,cqctx,sq,qR,qU,qmem,qNat,qPrefix⟩:=range_factor_stage_bounded A tape s b p used
      h hb hm hsmall hpc hflag P O hP hO safe storage M res hNat
    let q:=runFrom splitProgram A tape s cq
    obtain ⟨ca,hca,result,tNat,tPrefix⟩:=range_adjoint_all_paths_bounded A tape q b p used cqctx hb qpc qflag
      (roundedMatrixMul b P O) qU qR hsep sq M res qNat
    have full:=prefix_naturals_append A tape s q cq ca (M^(2^64)) rfl qPrefix tPrefix
    refine ⟨cq+ca,by nlinarith only [hcq,hca,hm],?_⟩
    rw [Operational.runFrom_add]
    exact ⟨SplitLateReturn.prepend s q _ b p used fq result (fun a _ hw=>qmem a hw),tNat,full⟩
  · obtain ⟨cs,hcs,fq,qpc,cqctx,qflag,sq,_,qNat,qPrefix,qmem⟩:=range_product_scan_bounded A tape s b p used
      h hpc hflag P O hP hO storage M res hNat
    let clock:=6+((24*p.m^3+13*p.m^2+4*p.m+5)+(5+cs))
    let q:=runFrom splitProgram A tape s clock
    have currentFlag : q.naturals 9=(if matrixMagnitudeSafe p.R (roundedMatrixMul b P O) then 0 else 1):=qflag
    have failed : q.naturals 9≠0:=by rw [currentFlag,if_neg safe];norm_num
    have result:=split_rejected_late_return A tape q .product b p used cqctx sq qpc failed
    have finish:=split_guard_rejected_steps A tape q .product qpc cqctx.status cqctx.zero failed
    have br:=split_reject_natural_bounds A tape q .product M qpc cqctx.status cqctx.zero failed res.literals qNat
    have full:=prefix_naturals_append A tape s q clock 3 (M^(2^64)) rfl qPrefix br.2
    refine ⟨clock+3,by dsimp [clock];nlinarith only [hcs,hm],?_⟩
    rw [Operational.runFrom_add,finish]
    refine ⟨SplitLateReturn.prepend s q _ b p used fq result (fun a _ hw=>qmem a hw),?_,full⟩
    intro j
    rw [←finish]
    exact br.1 j

end SchurFormal.LocalSplitVM
