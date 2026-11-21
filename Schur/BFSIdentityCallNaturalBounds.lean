module
public import Schur.BFSLevelIdentityCalls
public import Schur.StructuralCallBounds
public import Schur.StructuralLoopCallBounds
public import Schur.SubroutinePatchedJumpBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem identity_fill_call_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (count base M : ℕ)
    (hpc : s.pc=(identityFillEmbedding k).labels 0) (hs : s.status=.running)
    (hc : s.naturals 35=count) (hb : s.naturals 36=base)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hEnd : base+count≤M) :
    (∀r,(runFrom (levelProgram k) A tape s (4*count+4)).naturals r≤M) ∧
    (∀u,u≤4*count+4 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^4)) := by
  let e:=identityFillEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 s
  have source:=FillVM.fill_steps A tape src count base rfl hs hc hb
  have sourcePC : (runFrom FillVM.fillProgram A tape src (4*count+3)).pc=10:=by
    rw [source];exact (FillVM.fillAfter_frame src count base).1
  have sourceStatus : (runFrom FillVM.fillProgram A tape src (4*count+3)).status=.running:=by
    rw [source];exact (FillVM.fillAfter_frame src count base).2.2.2.trans hs
  have bounds:=linked_fill_natural_bounds e (fun _ hp=>hp) A tape s count base M hpc hs hc hb hM hNat hEnd
  exact subroutine_patched_jump_caller_bounds e 10 4 (controlLabel k 83 (by decide)) rfl
    (fun _ hp=>hp) (level_identityFill_return k) A tape s (4*count+3) M (M^(2^4)) hpc
    sourcePC sourceStatus (Nat.le_self_pow (by decide) M) bounds.2 bounds.1

theorem identity_diagonal_call_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (count base stride M : ℕ)
    (hpc : s.pc=(identityDiagonalEmbedding k).labels 0) (hs : s.status=.running)
    (hc : s.naturals 35=count) (hb : s.naturals 36=base) (hStride : s.naturals 37=stride)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hEnd : base+stride*count≤M) :
    (∀r,(runFrom (levelProgram k) A tape s (5*count+4)).naturals r≤M) ∧
    (∀u,u≤5*count+4 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^5)) := by
  let e:=identityDiagonalEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 s
  have source:=StridedFillVM.fill_steps A tape src count base stride rfl hs hc hb hStride
  have sourcePC : (runFrom StridedFillVM.stridedFillProgram A tape src (5*count+3)).pc=10:=by
    rw [source];exact (StridedFillVM.fillAfter_frame src count base stride).1
  have sourceStatus : (runFrom StridedFillVM.stridedFillProgram A tape src (5*count+3)).status=.running:=by
    rw [source];exact (StridedFillVM.fillAfter_frame src count base stride).2.2.2.trans hs
  have bounds:=linked_strided_fill_natural_bounds e (fun _ hp=>hp) A tape s count base stride M
    hpc hs hc hb hStride hM hNat hEnd
  exact subroutine_patched_jump_caller_bounds e 10 4 (controlLabel k 90 (by decide)) rfl
    (fun _ hp=>hp) (level_identityDiagonal_return k) A tape s (5*count+3) M (M^(2^5)) hpc
    sourcePC sourceStatus (Nat.le_self_pow (by decide) M) bounds.2 bounds.1

#print axioms identity_fill_call_natural_bounds
#print axioms identity_diagonal_call_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
