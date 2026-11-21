module
public import Schur.LinkedLabelFlow
public import Schur.LocalSplitProgram
public import Schur.LocalSplitLinking
public import Schur.SamplerMatrixDescriptor
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

@[expose] def PostRequestLabel (pc : Fin 6000) : Prop :=
  (150≤pc.val ∧ pc.val<300) ∨ (3207≤pc.val ∧ pc.val≠3219)

theorem fallback_post_safe (pc : Fin 6000) (hpc : PostRequestLabel pc) :
    InstructionLabelsSafe PostRequestLabel (splitFallback pc) := by
  unfold splitFallback
  split <;> simp_all [InstructionLabelsSafe,PostRequestLabel] <;> omega

theorem blockBody_post_safe_all (b : FiniteBlock splitShape)
    (mapped : ∀pc,PostRequestLabel (b.labels pc)) (continuation : PostRequestLabel b.continuation)
    (pc : Fin (b.source.extraLabels+1)) : InstructionLabelsSafe PostRequestLabel (blockBody b pc) := by
  unfold blockBody
  split
  · exact continuation
  · exact renameInstruction_labels_safe b.reals b.naturals b.labels b.literals PostRequestLabel mapped _

theorem split_block_post_safe (b : FiniteBlock splitShape) (hb : b∈splitBlocks)
    (pc : Fin (b.source.extraLabels+1)) (hpc : PostRequestLabel (b.labels pc)) :
    InstructionLabelsSafe PostRequestLabel (blockBody b pc) := by
  simp only [splitBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hp:=pc.isLt
    change pc.val<35 at hp
    change (150≤300+pc.val ∧ 300+pc.val<300) ∨ (3207≤300+pc.val ∧ 300+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<2500 at hp
    change (150≤400+pc.val ∧ 400+pc.val<300) ∨ (3207≤400+pc.val ∧ 400+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<11 at hp
    change (150≤3000+pc.val ∧ 3000+pc.val<300) ∨ (3207≤3000+pc.val ∧ 3000+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<11 at hp
    change (150≤3020+pc.val ∧ 3020+pc.val<300) ∨ (3207≤3020+pc.val ∧ 3020+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<19 at hp
    change (150≤3040+pc.val ∧ 3040+pc.val<300) ∨ (3207≤3040+pc.val ∧ 3040+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<19 at hp
    change (150≤3060+pc.val ∧ 3060+pc.val<300) ∨ (3207≤3060+pc.val ∧ 3060+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<13 at hp
    change (150≤3080+pc.val ∧ 3080+pc.val<300) ∨ (3207≤3080+pc.val ∧ 3080+pc.val≠3219) at hpc
    omega
  · have hp:=pc.isLt
    change pc.val<76 at hp
    change (150≤3100+pc.val ∧ 3100+pc.val<300) ∨ (3207≤3100+pc.val ∧ 3100+pc.val≠3219) at hpc
    omega
  · have sourceSafe : SamplerMatrixVM.LoopLabel pc := by
      change (150≤3200+pc.val ∧ 3200+pc.val<300) ∨ (3207≤3200+pc.val ∧ 3200+pc.val≠3219) at hpc
      unfold SamplerMatrixVM.LoopLabel
      omega
    unfold blockBody
    split
    · norm_num [InstructionLabelsSafe,PostRequestLabel,samplerBlock,splitBlock]
    · apply renameInstruction_labels_safe_of _ _ _ _ SamplerMatrixVM.LoopLabel PostRequestLabel
        (fun i hi=>by
          change (150≤3200+i.val ∧ 3200+i.val<300) ∨ (3207≤3200+i.val ∧ 3200+i.val≠3219)
          dsimp only [SamplerMatrixVM.LoopLabel] at hi
          omega)
      exact SamplerMatrixVM.matrix_program_labels_safe pc sourceSafe
  all_goals
    apply blockBody_post_safe_all
    · intro i
      first
      | change (150≤3700+i.val ∧ 3700+i.val<300) ∨ (3207≤3700+i.val ∧ 3700+i.val≠3219);omega
      | change (150≤3720+i.val ∧ 3720+i.val<300) ∨ (3207≤3720+i.val ∧ 3720+i.val≠3219);omega
      | change (150≤3770+i.val ∧ 3770+i.val<300) ∨ (3207≤3770+i.val ∧ 3770+i.val≠3219);omega
      | change (150≤3800+i.val ∧ 3800+i.val<300) ∨ (3207≤3800+i.val ∧ 3800+i.val≠3219);omega
      | change (150≤3900+i.val ∧ 3900+i.val<300) ∨ (3207≤3900+i.val ∧ 3900+i.val≠3219);omega
      | change (150≤4000+i.val ∧ 4000+i.val<300) ∨ (3207≤4000+i.val ∧ 4000+i.val≠3219);omega
      | change (150≤5510+i.val ∧ 5510+i.val<300) ∨ (3207≤5510+i.val ∧ 5510+i.val≠3219);omega
      | change (150≤5530+i.val ∧ 5530+i.val<300) ∨ (3207≤5530+i.val ∧ 5530+i.val≠3219);omega
      | change (150≤5600+i.val ∧ 5600+i.val<300) ∨ (3207≤5600+i.val ∧ 5600+i.val≠3219);omega
    · norm_num [PostRequestLabel,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,
        factorBlock,scanUBlock,scanRBlock,adjointBlock,splitBlock]

theorem split_post_request_code_safe (pc : Fin 6000) (hpc : PostRequestLabel pc) :
    InstructionLabelsSafe PostRequestLabel (splitProgram.code pc) := by
  exact linkedCode_labels_safe (s:=splitShape) splitFallback splitBlocks PostRequestLabel fallback_post_safe
    split_block_post_safe pc hpc

theorem split_after_request_pc_safe {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (hpc : PostRequestLabel s.pc) (steps : ℕ) :
    PostRequestLabel (runFrom splitProgram A tape s steps).pc := by
  induction steps with
  | zero=>exact hpc
  | succ steps ih=>
    exact transition_pc_safe A tape (runFrom splitProgram A tape s steps) PostRequestLabel ih
      (split_post_request_code_safe _ ih)

#print axioms fallback_post_safe
#print axioms blockBody_post_safe_all
#print axioms split_block_post_safe
#print axioms split_post_request_code_safe
#print axioms split_after_request_pc_safe
end SchurFormal.LocalSplitVM.RequestFlow
