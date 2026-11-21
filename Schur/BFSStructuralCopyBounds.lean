module
public import Schur.BFSLevelCopyReturn
public import Schur.StructuralCallBounds
public import Schur.JumpNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_copy_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (c : CopyVM.Config) (M : ℕ)
    (hpc : s.pc=(copyEmbedding k).labels 0)
    (hInputs : CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 s) c)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hStride : c.targetCol+c.cols≤c.targetStride)
    (hEnd : c.target+2*c.targetStride*(c.targetRow+c.rows)≤M) :
    (∀r,(runFrom (levelProgram k) A tape s ((20*c.cols+4)*c.rows+6)).naturals r≤M) ∧
    (∀u,u≤(20*c.cols+4)*c.rows+6 → ∀r,
      (runFrom (levelProgram k) A tape s u).naturals r≤M^(2^20)) := by
  let e:=copyEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 s
  let steps:=(20*c.cols+4)*c.rows+5
  obtain ⟨relation,_,_⟩:=level_copy_call k A tape s c hpc hInputs
  have pc : (runFrom (levelProgram k) A tape s steps).pc=e.labels 40 := by
    exact relation.1.trans (congrArg e.labels (CopyVM.copyAfter_frame src c).1)
  have status : (runFrom (levelProgram k) A tape s steps).status=.running :=
    relation.2.2.2.2.2.2.trans ((CopyVM.copyAfter_frame src c).2.2.2.trans hInputs.status)
  have bounds:=linked_copy_natural_bounds e (fun _ hp=>hp) A tape s c M hpc hInputs hM hNat hStride hEnd
  exact jump_return_natural_bounds A tape s steps M (M^(2^20)) (e.labels 40)
    (controlLabel k 190 (by decide)) (level_copy_return k) pc status
    (Nat.le_self_pow (by decide) M) bounds.2 bounds.1

#print axioms level_copy_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
