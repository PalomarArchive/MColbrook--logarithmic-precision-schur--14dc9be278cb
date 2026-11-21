module

public import Schur.SamplerEntryProgram

/-! Relocation interfaces for every actual Gaussian entry block. -/

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
open SchurFormal.SamplerWordPairVM SchurFormal.PowerTwoVM
open SchurFormal.SamplerBinadeVM SchurFormal.SamplerLogVM
open SchurFormal.SamplerAtanVM SchurFormal.SamplerTrigVM
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

@[expose] def EntryDisjoint (a b : FiniteBlock entryShape) : Prop :=
  ∀ i j, a.labels i ≠ b.labels j

instance entryDisjoint_decidable (a b : FiniteBlock entryShape) :
    Decidable (EntryDisjoint a b) := by
  unfold EntryDisjoint
  infer_instance

theorem entryBlocks_pairwise : entryBlocks.Pairwise EntryDisjoint := by
  have h9 : [entrySin].Pairwise EntryDisjoint := by simp
  have h8 : [entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl
      · exact labelOffset_ne 270 310 (by decide) (by decide) (by decide)
    · exact h9
  have h7 : [entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact labelOffset_ne 230 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 230 310 (by decide) (by decide) (by decide)
    · exact h8
  have h6 : [entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact labelOffset_ne 200 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 200 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 200 310 (by decide) (by decide) (by decide)
    · exact h7
  have h5 : [entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact labelOffset_ne 160 200 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 160 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 160 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 160 310 (by decide) (by decide) (by decide)
    · exact h6
  have h4 : [entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 130 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 130 200 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 130 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 130 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 130 310 (by decide) (by decide) (by decide)
    · exact h5
  have h3 : [entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 100 130 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 200 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 310 (by decide) (by decide) (by decide)
    · exact h4
  have h2 : [entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 80 100 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 130 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 200 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 310 (by decide) (by decide) (by decide)
    · exact h3
  have h1 : [entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 60 80 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 100 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 130 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 200 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 60 310 (by decide) (by decide) (by decide)
    · exact h2
  have h0 : [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin].Pairwise EntryDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 10 60 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 80 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 100 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 130 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 200 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 230 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 270 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 10 310 (by decide) (by decide) (by decide)
    · exact h1
  exact h0

theorem entry_prefix_disjoint
    (before after : List (FiniteBlock entryShape)) (b : FiniteBlock entryShape)
    (heq : entryBlocks = before ++ b :: after) :
    ∀ a ∈ before, ∀ i j, a.labels i ≠ b.labels j := by
  have h := entryBlocks_pairwise
  rw [heq] at h
  have hc := (List.pairwise_append.mp h).2.2
  intro a ha i j
  exact hc a ha b (by simp) i j

theorem entryConstants_first_three (i : Fin 3) :
    entryConstants (labelOffset 0 (by decide) i) = (i.val : ℚ) := by
  fin_cases i <;> rfl

@[expose] def entryWordsEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding pairProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [] [entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin]
    entryWords (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [] [entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryWords rfl)

@[expose] def entryPowerMEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding powerProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords] [entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin]
    entryPowerM (by intro i; exact Fin.elim0 i)
    (entry_prefix_disjoint [entryWords] [entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryPowerM rfl)

@[expose] def entryPowerDEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding powerProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM] [entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin]
    entryPowerD (by intro i; exact Fin.elim0 i)
    (entry_prefix_disjoint [entryWords, entryPowerM] [entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryPowerD rfl)

@[expose] def entryBinadeEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding binadeProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD] [entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin]
    entryBinade (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD] [entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryBinade rfl)

@[expose] def entryLogVEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding logProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD, entryBinade] [entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin]
    entryLogV (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade] [entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryLogV rfl)

@[expose] def entryLogTwoEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding logProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV] [entryAtanFive, entryAtan239, entryCos, entrySin]
    entryLogTwo (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV] [entryAtanFive, entryAtan239, entryCos, entrySin] entryLogTwo rfl)

@[expose] def entryAtanFiveEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding atanProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo] [entryAtan239, entryCos, entrySin]
    entryAtanFive (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo] [entryAtan239, entryCos, entrySin] entryAtanFive rfl)

@[expose] def entryAtan239Embedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding atanProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive] [entryCos, entrySin]
    entryAtan239 (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive] [entryCos, entrySin] entryAtan239 rfl)

@[expose] def entryCosEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding trigProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239] [entrySin]
    entryCos (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239] [entrySin] entryCos rfl)

@[expose] def entrySinEmbedding (fallback : Fin 411 → ShapeCode entryShape) :
    SubroutineEmbedding trigProgram (linkedProgram entryShape entryConstants fallback entryBlocks) := by
  exact @finiteBlockEmbedding entryShape entryConstants fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos] []
    entrySin (by intro i; fin_cases i <;> rfl)
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos] [] entrySin rfl)



theorem linkedCode_uncovered {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels + 1) → ShapeCode shape)
    (blocks : List (FiniteBlock shape)) (pc : Fin (shape.extraLabels + 1))
    (h : ∀ b ∈ blocks, ∀ i, b.labels i ≠ pc) :
    linkedCode fallback blocks pc = fallback pc := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [linkedCode, blockCodeAt_none b pc
      (fun i => h b (by simp) i), Option.getD_none]
    exact ih (fun c hc i => h c (by simp [hc]) i)

@[expose] def EntryControl (pc : Fin 411) : Prop :=
  pc.val ≤ 5 ∨ (50 ≤ pc.val ∧ pc.val ≤ 54) ∨
  (68 ≤ pc.val ∧ pc.val ≤ 71) ∨ (88 ≤ pc.val ∧ pc.val ≤ 93) ∨
  (122 ≤ pc.val ∧ pc.val ≤ 125) ∨ (157 ≤ pc.val ∧ pc.val ≤ 159) ∨
  (187 ≤ pc.val ∧ pc.val ≤ 195) ∨ (227 ≤ pc.val ∧ pc.val ≤ 229) ∨
  (257 ≤ pc.val ∧ pc.val ≤ 268) ∨ (299 ≤ pc.val ∧ pc.val ≤ 302) ∨
  (339 ≤ pc.val ∧ pc.val ≤ 341) ∨ pc.val = 400 ∨ pc.val = 410

instance entryControl_decidable (pc : Fin 411) : Decidable (EntryControl pc) := by
  unfold EntryControl
  infer_instance

theorem entry_controls_uncovered (pc : Fin 411) (hpc : EntryControl pc) :
    ∀ b ∈ entryBlocks, ∀ i, b.labels i ≠ pc := by
  intro b hb
  simp only [entryBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro i he
    have hv := congrArg Fin.val he
    change 10 + i.val = pc.val at hv
    have hi : i.val < 40 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 60 + i.val = pc.val at hv
    have hi : i.val < 8 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 80 + i.val = pc.val at hv
    have hi : i.val < 8 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 100 + i.val = pc.val at hv
    have hi : i.val < 22 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 130 + i.val = pc.val at hv
    have hi : i.val < 27 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 160 + i.val = pc.val at hv
    have hi : i.val < 27 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 200 + i.val = pc.val at hv
    have hi : i.val < 27 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 230 + i.val = pc.val at hv
    have hi : i.val < 27 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 270 + i.val = pc.val at hv
    have hi : i.val < 29 := i.isLt
    unfold EntryControl at hpc
    omega
  · intro i he
    have hv := congrArg Fin.val he
    change 310 + i.val = pc.val at hv
    have hi : i.val < 29 := i.isLt
    unfold EntryControl at hpc
    omega

theorem entry_control_code (fallback : Fin 411 → ShapeCode entryShape)
    (pc : Fin 411) (hpc : EntryControl pc) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code pc = fallback pc :=
  @linkedCode_uncovered entryShape fallback entryBlocks pc (entry_controls_uncovered pc hpc)

theorem entryWords_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 49 =
      .jump 50 :=
  @linkedCode_return entryShape fallback [] [entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryWords
    (entry_prefix_disjoint [] [entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryWords rfl)

theorem entryPowerM_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 67 =
      .jump 68 :=
  @linkedCode_return entryShape fallback [entryWords] [entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryPowerM
    (entry_prefix_disjoint [entryWords] [entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryPowerM rfl)

theorem entryPowerD_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 87 =
      .jump 88 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM] [entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryPowerD
    (entry_prefix_disjoint [entryWords, entryPowerM] [entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryPowerD rfl)

theorem entryBinade_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 121 =
      .jump 122 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD] [entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryBinade
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD] [entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryBinade rfl)

theorem entryLogV_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 156 =
      .jump 157 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD, entryBinade] [entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryLogV
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade] [entryLogTwo, entryAtanFive, entryAtan239, entryCos, entrySin] entryLogV rfl)

theorem entryLogTwo_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 186 =
      .jump 187 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV] [entryAtanFive, entryAtan239, entryCos, entrySin] entryLogTwo
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV] [entryAtanFive, entryAtan239, entryCos, entrySin] entryLogTwo rfl)

theorem entryAtanFive_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 226 =
      .jump 227 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo] [entryAtan239, entryCos, entrySin] entryAtanFive
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo] [entryAtan239, entryCos, entrySin] entryAtanFive rfl)

theorem entryAtan239_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 256 =
      .jump 257 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive] [entryCos, entrySin] entryAtan239
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive] [entryCos, entrySin] entryAtan239 rfl)

theorem entryCos_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 298 =
      .jump 299 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239] [entrySin] entryCos
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239] [entrySin] entryCos rfl)

theorem entrySin_return_code (fallback : Fin 411 → ShapeCode entryShape) :
    (linkedProgram entryShape entryConstants fallback entryBlocks).code 338 =
      .jump 339 :=
  @linkedCode_return entryShape fallback [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos] [] entrySin
    (entry_prefix_disjoint [entryWords, entryPowerM, entryPowerD, entryBinade, entryLogV, entryLogTwo, entryAtanFive, entryAtan239, entryCos] [] entrySin rfl)

end SchurFormal.SamplerEntryVM
