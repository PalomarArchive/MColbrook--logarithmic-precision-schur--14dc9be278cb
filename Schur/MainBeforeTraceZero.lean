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

@[expose] noncomputable def AfterRangeLabel (pc : Fin (mainShape.extraLabels+1)) : Prop :=
  (850 ≤ pc.val ∧ pc.val < 1024) ∨ familyLabelStart mainSources 9 ≤ pc.val

theorem descriptor_is_after_range : AfterRangeLabel (mainEmbedding_9.labels 4439) := by
  right
  change familyLabelStart mainSources 9 ≤ familyLabelStart mainSources 9+4439
  omega

theorem after_range_fallback_labels_safe (pc : Fin (mainShape.extraLabels+1))
    (final : AfterRangeLabel pc) : InstructionLabelsSafe AfterRangeLabel (mainFallback pc) := by
  have large : 850 ≤ pc.val := by
    dsimp only [AfterRangeLabel,familyLabelStart] at final
    omega
  unfold mainFallback
  split
  · omega
  · split <;> simp_all [InstructionLabelsSafe,AfterRangeLabel,mainPC,mainEntry,familyLabelStart] <;> omega

theorem after_range_block_labels_safe (block : FiniteBlock mainShape) (member : block∈mainBlocks)
    (i : Fin (block.source.extraLabels+1)) (final : AfterRangeLabel (block.labels i)) :
    InstructionLabelsSafe AfterRangeLabel (blockBody block i) := by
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
  have isLast : 9 ≤ j.val := by
    have width:=family_label_width mainSources j
    have idx:=i.isLt
    change i.val<(mainSources j).extraLabels+1 at idx
    change (850 ≤ familyLabelStart mainSources j+i.val ∧
        familyLabelStart mainSources j+i.val < 1024) ∨
      familyLabelStart mainSources 9 ≤ familyLabelStart mainSources j+i.val at final
    by_contra earlier
    have mul := Nat.mul_le_mul_right (familyLabelWidth mainSources)
      (show j.val+1≤9 by omega)
    simp only [Nat.add_mul,Nat.one_mul] at mul
    dsimp only [familyLabelStart] at final
    omega
  have alternatives : j=9 ∨ j=10 := by
    have hj:=j.isLt
    have values : j.val=9 ∨ j.val=10 := by omega
    exact values.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))
  rcases alternatives with rfl|rfl
  all_goals
    unfold blockBody
    split
    · first
      | change AfterRangeLabel (mainPC 850)
        norm_num [AfterRangeLabel,mainPC]
      | change AfterRangeLabel (mainPC 950)
        norm_num [AfterRangeLabel,mainPC]
    · apply renameInstruction_labels_safe
      intro next
      right
      first
      | change familyLabelStart mainSources 9 ≤ familyLabelStart mainSources 9+next.val
        omega
      | change 1024+9*familyLabelWidth mainSources ≤ 1024+10*familyLabelWidth mainSources+next.val
        omega

theorem after_range_program_labels_safe (pc : Fin (mainShape.extraLabels+1))
    (final : AfterRangeLabel pc) : InstructionLabelsSafe AfterRangeLabel (mainProgram.code pc) :=
  linkedCode_labels_safe mainFallback mainBlocks AfterRangeLabel after_range_fallback_labels_safe
    after_range_block_labels_safe pc final

theorem after_range_stays {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (afterRange : AfterRangeLabel s.pc) (steps : ℕ) :
    AfterRangeLabel (runFrom mainProgram A tape s steps).pc := by
  induction steps with
  | zero => exact afterRange
  | succ steps ih =>
    change AfterRangeLabel (transition mainProgram A tape (runFrom mainProgram A tape s steps)).pc
    exact transition_pc_safe (P:=mainProgram) A tape (runFrom mainProgram A tape s steps)
      AfterRangeLabel ih (after_range_program_labels_safe _ ih)

theorem main_no_request_before_endpoint {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (steps : ℕ)
    (before : ¬AfterRangeLabel (runFrom mainProgram A tape s steps).pc)
    (i : ℕ) (hi : i ≤ steps) :
    mainRangeRequest (runFrom mainProgram A tape s i)=none := by
  apply main_range_request_elsewhere
  right
  intro descriptor
  have atHook : AfterRangeLabel (runFrom mainProgram A tape s i).pc := by
    rw [descriptor]
    exact descriptor_is_after_range
  have later:=after_range_stays A tape (runFrom mainProgram A tape s i) atHook (steps-i)
  rw [←runFrom_add,show i+(steps-i)=steps by omega] at later
  exact before later

theorem main_trace_zero_before_endpoint {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (steps : ℕ)
    (before : ¬AfterRangeLabel (runFrom mainProgram A tape s steps).pc) :
    traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape s steps=0 := by
  unfold traceSum
  apply Finset.sum_eq_zero
  intro i hi
  change AdaptiveHistory.rangeRequestCharge (mainRangeRequest (runFrom mainProgram A tape s i))=0
  rw [main_no_request_before_endpoint A tape s steps before i (by
    have:=Finset.mem_range.mp hi;omega)]
  rfl

end SchurFormal.MainProof
