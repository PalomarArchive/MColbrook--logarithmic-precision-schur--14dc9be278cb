module
public import Schur.BFSLevelSuffixGuard
public import Schur.LinkedComponentBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_guard_bounded_call {inputOrder cap m : ℕ}
    (k : LocalSplitKernel) (site : SuffixGuardSite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (base M : ℕ) (R : ℝ) (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=(suffixGuardEmbedding k site).labels 0) (hs : s.status=.running)
    (hc : s.naturals 35=2*m*m) (hb : s.naturals 36=base)
    (hlo : realValue (s.reals 16)=-(R^100/4)) (hhi : realValue (s.reals 17)=R^100/4)
    (hmem : MultiplyVM.memoryMatrix m base s.memory=C)
    (hNat : ∀r,s.naturals r≤M) (hEnd : base+2*m*m+1≤M) :
    ∃steps≤12*m*m+5,
      let result:=runFrom (levelProgram k) A tape s steps
      SuffixCallFrame k s result ∧ result.pc=(suffixGuardEmbedding k site).labels 12 ∧
      result.naturals 41=(if matrixMagnitudeSafe R C then 0 else 1) ∧ result.memory=s.memory ∧
      (∀r,result.naturals r≤M) ∧ (∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M) := by
  let e:=suffixGuardEmbedding k site
  let src:=projectState e.toRegisterEmbedding 0 s
  have e3 : e.naturals 3=35:=by cases site <;>rfl
  have e4 : e.naturals 4=36:=by cases site <;>rfl
  have e9 : e.naturals 9=41:=by cases site <;>rfl
  have e0 : e.reals 0=16:=by cases site <;>rfl
  have e1 : e.reals 1=17:=by cases site <;>rfl
  obtain ⟨steps,hsteps,pc,status,flag,memory,precision,bits,_⟩:=MagnitudeScanVM.scan_matrix_return A tape src base R C rfl hs
    (by simpa only [src,projectState,e3] using hc) (by simpa only [src,projectState,e4] using hb)
    (by simpa only [src,projectState,e0] using hlo) (by simpa only [src,projectState,e1] using hhi)
    (fun i j=>congrFun (congrFun hmem i) j)
  have active : ∀pc,pc≠12 → e.active pc:=by intro pc h;cases site <;>exact h
  have frame:=suffix_call_frame k e
    (by intro i;rw [suffixGuardEmbedding_reals];have hi:=i.isLt;change i.val<3 at hi;omega)
    (by intro i;rw [suffixGuardEmbedding_naturals];have hi:=i.isLt;change i.val<10 at hi;omega)
    12 0 rfl active A tape s steps hpc ⟨pc,status,precision,bits⟩
  have bounds:=linked_magnitude_scan_natural_bounds e active A tape s (2*m*m) base steps M hpc hs
    (by simpa only [e3] using hc) (by simpa only [e4] using hb) status hNat (by omega)
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,frame.2.2.1.trans memory,bounds.2,bounds.1⟩
  rw [←e9,frame.2.2.2 9]
  exact flag

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
