module
public import Schur.QRFactorProgram

public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.CopyVM SchurFormal.FillVM SchurFormal.StridedFillVM
open SchurFormal.QRUnitVM SchurFormal.QRApplyVM SchurFormal.QRTriMaskVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000

@[expose] def FactorDisjoint (a b : FiniteBlock factorShape) : Prop :=
  ∀ i j,a.labels i≠b.labels j

theorem factorBlocks_pairwise : factorBlocks.Pairwise FactorDisjoint := by
  have h7 : [factorMask].Pairwise FactorDisjoint := by
    simp
  have h6 : [factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl
      · exact labelOffset_ne 650 1200 (by decide) (by decide) (by decide)
    · exact h7
  have h5 : [factorUnit,factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl
      · exact labelOffset_ne 320 650 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 320 1200 (by decide) (by decide) (by decide)
    · exact h6
  have h4 : [factorTailZero,factorUnit,factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact labelOffset_ne 280 320 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 280 650 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 280 1200 (by decide) (by decide) (by decide)
    · exact h5
  have h3 : [factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact labelOffset_ne 220 280 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 220 320 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 220 650 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 220 1200 (by decide) (by decide) (by decide)
    · exact h4
  have h2 : [factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 170 220 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 170 280 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 170 320 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 170 650 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 170 1200 (by decide) (by decide) (by decide)
    · exact h3
  have h1 : [factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 150 170 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 150 220 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 150 280 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 150 320 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 150 650 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 150 1200 (by decide) (by decide) (by decide)
    · exact h2
  have h0 : [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask].Pairwise FactorDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 100 150 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 170 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 220 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 280 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 320 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 650 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 100 1200 (by decide) (by decide) (by decide)
    · exact h1
  exact h0

theorem factor_prefix_disjoint
    (before after : List (FiniteBlock factorShape)) (b : FiniteBlock factorShape)
    (heq : factorBlocks=before++b::after) :
    ∀ a∈before,∀ i j,a.labels i≠b.labels j := by
  have h := factorBlocks_pairwise
  rw [heq] at h
  have hc := (List.pairwise_append.mp h).2.2
  intro a ha i j
  exact hc a ha b (by simp) i j

@[expose] def factorInputCopyEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding copyProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [] [factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorInputCopy
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [] [factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorInputCopy rfl)

@[expose] def factorZeroIdentityEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding fillProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy] [factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorZeroIdentity
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy] [factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorZeroIdentity rfl)

@[expose] def factorIdentityDiagonalEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding stridedFillProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy,factorZeroIdentity] [factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorIdentityDiagonal
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy,factorZeroIdentity] [factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorIdentityDiagonal rfl)

@[expose] def factorColumnCopyEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding copyProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal] [factorTailZero,factorUnit,factorApply,factorMask] factorColumnCopy
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal] [factorTailZero,factorUnit,factorApply,factorMask] factorColumnCopy rfl)

@[expose] def factorTailZeroEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding fillProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy] [factorUnit,factorApply,factorMask] factorTailZero
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy] [factorUnit,factorApply,factorMask] factorTailZero rfl)

@[expose] def factorUnitEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding unitProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero] [factorApply,factorMask] factorUnit
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero] [factorApply,factorMask] factorUnit rfl)

@[expose] def factorApplyEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding applyProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit] [factorMask] factorApply
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit] [factorMask] factorApply rfl)

@[expose] def factorMaskEmbedding (fallback : Fin 1501 → ShapeCode factorShape) :
    SubroutineEmbedding triMaskProgram (linkedProgram factorShape factorConstants fallback factorBlocks) := by
  exact @finiteBlockEmbedding factorShape factorConstants fallback
    [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply] [] factorMask
    (by intro i;fin_cases i <;> rfl)
    (factor_prefix_disjoint [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply] [] factorMask rfl)

theorem factor_linkedCode_uncovered
    (fallback : Fin 1501 → ShapeCode factorShape) (bs : List (FiniteBlock factorShape))
    (pc : Fin 1501) (h : ∀ b∈bs,∀ i,b.labels i≠pc) :
    linkedCode fallback bs pc=fallback pc := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hn := blockCodeAt_none b pc (fun i => h b (by simp) i)
    simp only [linkedCode,hn,Option.getD_none]
    exact ih (fun c hc i => h c (by simp [hc]) i)

@[expose] def FactorControl (pc : Fin 1501) : Prop :=
  pc.val<100 ∨ (141≤pc.val ∧ pc.val<150) ∨ (161≤pc.val ∧ pc.val<170) ∨
  (181≤pc.val ∧ pc.val<220) ∨ (261≤pc.val ∧ pc.val<280) ∨
  (291≤pc.val ∧ pc.val<320) ∨ (571≤pc.val ∧ pc.val<650) ∨
  (1051≤pc.val ∧ pc.val<1200) ∨ 1351≤pc.val

theorem factor_control_code (pc : Fin 1501) (h : FactorControl pc) :
    factorProgram.code pc=factorFallback pc := by
  apply factor_linkedCode_uncovered
  intro b hb i
  simp only [factorBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Fin.ne_of_val_ne
    change 100+i.val≠pc.val
    have hi := i.isLt
    change i.val<41 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 150+i.val≠pc.val
    have hi := i.isLt
    change i.val<11 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 170+i.val≠pc.val
    have hi := i.isLt
    change i.val<11 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 220+i.val≠pc.val
    have hi := i.isLt
    change i.val<41 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 280+i.val≠pc.val
    have hi := i.isLt
    change i.val<11 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 320+i.val≠pc.val
    have hi := i.isLt
    change i.val<251 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 650+i.val≠pc.val
    have hi := i.isLt
    change i.val<401 at hi
    unfold FactorControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 1200+i.val≠pc.val
    have hi := i.isLt
    change i.val<151 at hi
    unfold FactorControl at h
    omega

theorem factor_return_code
    (before after : List (FiniteBlock factorShape)) (b : FiniteBlock factorShape)
    (heq : factorBlocks=before++b::after) :
    factorProgram.code (b.labels b.returnLabel)=.jump b.continuation := by
  change linkedCode factorFallback factorBlocks (b.labels b.returnLabel)=_
  rw [heq]
  exact linkedCode_return factorFallback before after b (factor_prefix_disjoint before after b heq)

end SchurFormal.QRFactorVM
