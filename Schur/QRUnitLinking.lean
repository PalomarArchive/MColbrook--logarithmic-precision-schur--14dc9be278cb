module

public import Schur.QRUnitProgram

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRNormVM SchurFormal.QRPhaseVM
open SchurFormal.QRLeadingVM SchurFormal.QRAxpyVM SchurFormal.QRNormalizeVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000

@[expose] def UnitDisjoint (a b : FiniteBlock unitShape) : Prop :=
  ∀ i j,a.labels i≠b.labels j

theorem unitBlocks_pairwise : unitBlocks.Pairwise UnitDisjoint := by
  have h5 : [unitNormalize].Pairwise UnitDisjoint := by
    simp
  have h4 : [unitNormV,unitNormalize].Pairwise UnitDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl
      · exact labelOffset_ne 160 190 (by decide) (by decide) (by decide)
    · exact h5
  have h3 : [unitLeading,unitNormV,unitNormalize].Pairwise UnitDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl
      · exact labelOffset_ne 140 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 140 190 (by decide) (by decide) (by decide)
    · exact h4
  have h2 : [unitCopy,unitLeading,unitNormV,unitNormalize].Pairwise UnitDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact labelOffset_ne 80 140 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 80 190 (by decide) (by decide) (by decide)
    · exact h3
  have h1 : [unitPhase,unitCopy,unitLeading,unitNormV,unitNormalize].Pairwise UnitDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact labelOffset_ne 50 80 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 50 140 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 50 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 50 190 (by decide) (by decide) (by decide)
    · exact h2
  have h0 : [unitNormX,unitPhase,unitCopy,unitLeading,unitNormV,unitNormalize].Pairwise UnitDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 20 50 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 80 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 140 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 160 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 190 (by decide) (by decide) (by decide)
    · exact h1
  exact h0

theorem unit_prefix_disjoint
    (before after : List (FiniteBlock unitShape)) (b : FiniteBlock unitShape)
    (heq : unitBlocks=before++b::after) :
    ∀ a∈before,∀ i j,a.labels i≠b.labels j := by
  have h := unitBlocks_pairwise
  rw [heq] at h
  have hc := (List.pairwise_append.mp h).2.2
  intro a ha i j
  exact hc a ha b (by simp) i j

@[expose] def unitNormXEmbedding (fallback : Fin 251 → ShapeCode unitShape) :
    SubroutineEmbedding normProgram (linkedProgram unitShape unitConstants fallback unitBlocks) := by
  exact @finiteBlockEmbedding unitShape unitConstants fallback
    [] [unitPhase,unitCopy,unitLeading,unitNormV,unitNormalize] unitNormX
    (by intro i;fin_cases i <;> rfl)
    (unit_prefix_disjoint [] [unitPhase,unitCopy,unitLeading,unitNormV,unitNormalize] unitNormX rfl)

@[expose] def unitPhaseEmbedding (fallback : Fin 251 → ShapeCode unitShape) :
    SubroutineEmbedding phaseProgram (linkedProgram unitShape unitConstants fallback unitBlocks) := by
  exact @finiteBlockEmbedding unitShape unitConstants fallback
    [unitNormX] [unitCopy,unitLeading,unitNormV,unitNormalize] unitPhase
    (by intro i;fin_cases i <;> rfl)
    (unit_prefix_disjoint [unitNormX] [unitCopy,unitLeading,unitNormV,unitNormalize] unitPhase rfl)

@[expose] def unitCopyEmbedding (fallback : Fin 251 → ShapeCode unitShape) :
    SubroutineEmbedding axpyProgram (linkedProgram unitShape unitConstants fallback unitBlocks) := by
  exact @finiteBlockEmbedding unitShape unitConstants fallback
    [unitNormX,unitPhase] [unitLeading,unitNormV,unitNormalize] unitCopy
    (by intro i;fin_cases i <;> rfl)
    (unit_prefix_disjoint [unitNormX,unitPhase] [unitLeading,unitNormV,unitNormalize] unitCopy rfl)

@[expose] def unitLeadingEmbedding (fallback : Fin 251 → ShapeCode unitShape) :
    SubroutineEmbedding leadingProgram (linkedProgram unitShape unitConstants fallback unitBlocks) := by
  exact @finiteBlockEmbedding unitShape unitConstants fallback
    [unitNormX,unitPhase,unitCopy] [unitNormV,unitNormalize] unitLeading
    (by intro i;fin_cases i <;> rfl)
    (unit_prefix_disjoint [unitNormX,unitPhase,unitCopy] [unitNormV,unitNormalize] unitLeading rfl)

@[expose] def unitNormVEmbedding (fallback : Fin 251 → ShapeCode unitShape) :
    SubroutineEmbedding normProgram (linkedProgram unitShape unitConstants fallback unitBlocks) := by
  exact @finiteBlockEmbedding unitShape unitConstants fallback
    [unitNormX,unitPhase,unitCopy,unitLeading] [unitNormalize] unitNormV
    (by intro i;fin_cases i <;> rfl)
    (unit_prefix_disjoint [unitNormX,unitPhase,unitCopy,unitLeading] [unitNormalize] unitNormV rfl)

@[expose] def unitNormalizeEmbedding (fallback : Fin 251 → ShapeCode unitShape) :
    SubroutineEmbedding normalizeProgram (linkedProgram unitShape unitConstants fallback unitBlocks) := by
  exact @finiteBlockEmbedding unitShape unitConstants fallback
    [unitNormX,unitPhase,unitCopy,unitLeading,unitNormV] [] unitNormalize
    (by intro i;fin_cases i <;> rfl)
    (unit_prefix_disjoint [unitNormX,unitPhase,unitCopy,unitLeading,unitNormV] [] unitNormalize rfl)

theorem unit_linkedCode_uncovered
    (fallback : Fin 251 → ShapeCode unitShape) (bs : List (FiniteBlock unitShape))
    (pc : Fin 251) (h : ∀ b∈bs,∀ i,b.labels i≠pc) :
    linkedCode fallback bs pc=fallback pc := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hn := blockCodeAt_none b pc (fun i => h b (by simp) i)
    simp only [linkedCode,hn,Option.getD_none]
    exact ih (fun c hc i => h c (by simp [hc]) i)

@[expose] def UnitControl (pc : Fin 251) : Prop :=
  pc.val<20 ∨ (37≤pc.val ∧ pc.val<50) ∨ (62≤pc.val ∧ pc.val<80) ∨
  (121≤pc.val ∧ pc.val<140) ∨ (145≤pc.val ∧ pc.val<160) ∨
  (177≤pc.val ∧ pc.val<190) ∨ 214≤pc.val

theorem unit_control_code (pc : Fin 251) (h : UnitControl pc) :
    unitProgram.code pc=unitFallback pc := by
  apply unit_linkedCode_uncovered
  intro b hb i
  simp only [unitBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · apply Fin.ne_of_val_ne
    change 20+i.val≠pc.val
    have hi := i.isLt
    change i.val<17 at hi
    unfold UnitControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 50+i.val≠pc.val
    have hi := i.isLt
    change i.val<12 at hi
    unfold UnitControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 80+i.val≠pc.val
    have hi := i.isLt
    change i.val<41 at hi
    unfold UnitControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 140+i.val≠pc.val
    have hi := i.isLt
    change i.val<5 at hi
    unfold UnitControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 160+i.val≠pc.val
    have hi := i.isLt
    change i.val<17 at hi
    unfold UnitControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 190+i.val≠pc.val
    have hi := i.isLt
    change i.val<24 at hi
    unfold UnitControl at h
    omega

theorem unit_return_code
    (before after : List (FiniteBlock unitShape)) (b : FiniteBlock unitShape)
    (heq : unitBlocks=before++b::after) :
    unitProgram.code (b.labels b.returnLabel)=.jump b.continuation := by
  change linkedCode unitFallback unitBlocks (b.labels b.returnLabel)=_
  rw [heq]
  exact linkedCode_return unitFallback before after b (unit_prefix_disjoint before after b heq)

end SchurFormal.QRUnitVM
