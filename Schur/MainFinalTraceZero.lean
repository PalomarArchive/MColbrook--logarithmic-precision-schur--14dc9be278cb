module
public import Schur.MainRangeRequests
public import Schur.DescriptorTrace
public import Schur.LinkedLabelFlow
public section
namespace SchurFormal.MainProof
open MainVM Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

@[expose] noncomputable def FinalLabel (pc : Fin (mainShape.extraLabels+1)) : Prop :=
  (850 ≤ pc.val ∧ pc.val < 1024) ∨ familyLabelStart mainSources 10 ≤ pc.val

theorem final_label_misses_descriptor (pc : Fin (mainShape.extraLabels+1))
    (final : FinalLabel pc) : pc≠mainEmbedding_9.labels 4439 := by
  intro equal
  have value:=congrArg Fin.val equal
  change pc.val=familyLabelStart mainSources 9+4439 at value
  have small : 4439 < (mainSources 9).extraLabels+1 := by
    change 4439 < BFSLevelVM.actualSubdivisionProgram.extraLabels+1
    decide
  have width:=family_label_width mainSources (9:Fin 11)
  dsimp only [FinalLabel,familyLabelStart] at final value width
  omega

theorem final_fallback_labels_safe (pc : Fin (mainShape.extraLabels+1))
    (final : FinalLabel pc) : InstructionLabelsSafe FinalLabel (mainFallback pc) := by
  have large : 850 ≤ pc.val := by
    dsimp only [FinalLabel,familyLabelStart] at final
    omega
  unfold mainFallback
  split
  · omega
  · split <;> simp_all [InstructionLabelsSafe,FinalLabel,mainPC,mainEntry,familyLabelStart] <;> omega

theorem final_block_labels_safe (block : FiniteBlock mainShape) (member : block∈mainBlocks)
    (i : Fin (block.source.extraLabels+1)) (final : FinalLabel (block.labels i)) :
    InstructionLabelsSafe FinalLabel (blockBody block i) := by
  have memberIndex : ∃j : Fin 11, block=mainBlock j := by
    simp only [mainBlocks,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
    · exact ⟨7,rfl⟩
    · exact ⟨8,rfl⟩
    · exact ⟨9,rfl⟩
    · exact ⟨10,rfl⟩
  obtain ⟨j,rfl⟩:=memberIndex
  have isLast : j=10 := by
    have width:=family_label_width mainSources j
    have idx:=i.isLt
    change i.val<(mainSources j).extraLabels+1 at idx
    change (850 ≤ familyLabelStart mainSources j+i.val ∧
        familyLabelStart mainSources j+i.val < 1024) ∨
      familyLabelStart mainSources 10 ≤ familyLabelStart mainSources j+i.val at final
    have hj:=j.isLt
    have notEarlier : 10 ≤ j.val := by
      by_contra earlier
      have mul := Nat.mul_le_mul_right (familyLabelWidth mainSources)
        (show j.val+1≤10 by omega)
      simp only [Nat.add_mul,Nat.one_mul] at mul
      dsimp only [familyLabelStart] at final
      omega
    apply Fin.ext
    omega
  subst j
  unfold blockBody
  split
  · change FinalLabel (mainPC 950)
    norm_num [FinalLabel,mainPC]
  · apply renameInstruction_labels_safe
    intro next
    right
    change familyLabelStart mainSources 10 ≤ familyLabelStart mainSources 10+next.val
    omega

theorem final_program_labels_safe (pc : Fin (mainShape.extraLabels+1))
    (final : FinalLabel pc) : InstructionLabelsSafe FinalLabel (mainProgram.code pc) :=
  linkedCode_labels_safe mainFallback mainBlocks FinalLabel final_fallback_labels_safe
    final_block_labels_safe pc final

theorem main_final_no_request {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (final : FinalLabel s.pc) (steps : ℕ) :
    mainRangeRequest (runFrom mainProgram A tape s steps)=none := by
  have safe : FinalLabel (runFrom mainProgram A tape s steps).pc := by
    induction steps with
    | zero => exact final
    | succ steps ih =>
      change FinalLabel (transition mainProgram A tape (runFrom mainProgram A tape s steps)).pc
      exact transition_pc_safe (P:=mainProgram) A tape (runFrom mainProgram A tape s steps)
        FinalLabel ih (final_program_labels_safe _ ih)
  exact main_range_request_elsewhere _ (Or.inr (final_label_misses_descriptor _ safe))

theorem main_final_trace_zero {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (final : FinalLabel s.pc) (steps : ℕ) :
    traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape s steps=0 := by
  unfold traceSum
  apply Finset.sum_eq_zero
  intro i _
  change AdaptiveHistory.rangeRequestCharge (mainRangeRequest (runFrom mainProgram A tape s i))=0
  rw [main_final_no_request A tape s final i]
  rfl

end SchurFormal.MainProof
