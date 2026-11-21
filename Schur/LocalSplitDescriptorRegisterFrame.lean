module
public import Schur.LinkedNaturalFlow
public import Schur.LocalSplitNaturalFrame
public import Schur.LocalSplitDescriptorUnique
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

theorem split_nonpost_no_used_write (pc : Fin 6000) (hpc : ¬PostRequestLabel pc) :
    ¬writesNatural (splitProgram.code pc) 135 := by
  apply linkedCode_no_natural_write_at (shape:=splitShape) splitFallback splitBlocks 135 pc
  · unfold splitFallback
    split <;>simp_all [writesNatural,PostRequestLabel] <;>omega
  · intro block hb i heq
    have low:=split_blocks_natural_low block hb i
    have value:=congrArg Fin.val heq
    change (block.naturals i).val=135 at value
    omega

theorem split_used_at_descriptor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (steps : ℕ)
    (descriptor : (runFrom splitProgram A tape s steps).pc=3219) :
    (runFrom splitProgram A tape s steps).naturals 135=s.naturals 135 := by
  apply runFrom_natural_frame A tape s 135 steps
  intro i hi
  apply split_nonpost_no_used_write
  intro post
  have impossible:=split_after_request_pc_safe A tape (runFrom splitProgram A tape s i) post (steps-i)
  rw [←runFrom_add,show i+(steps-i)=steps by omega,descriptor] at impossible
  norm_num [PostRequestLabel] at impossible

theorem split_inputs_at_descriptor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (steps : ℕ)
    (descriptor : (runFrom splitProgram A tape s steps).pc=3219) :
    (runFrom splitProgram A tape s steps).naturals 128=s.naturals 128 ∧
    (runFrom splitProgram A tape s steps).naturals 136=s.naturals 136 ∧
    (runFrom splitProgram A tape s steps).naturals 135=s.naturals 135 := by
  refine ⟨split_protected_natural_frame A tape s steps 128 (by norm_num [ProtectedSplitNatural]),
    split_protected_natural_frame A tape s steps 136 (by norm_num [ProtectedSplitNatural]),
    split_used_at_descriptor A tape s steps descriptor⟩

#print axioms split_nonpost_no_used_write
#print axioms split_used_at_descriptor
#print axioms split_inputs_at_descriptor
end SchurFormal.LocalSplitVM.RequestFlow
