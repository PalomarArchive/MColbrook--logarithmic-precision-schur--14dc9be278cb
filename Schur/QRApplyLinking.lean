module

public import Schur.QRApplyProgram

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRReverseVM SchurFormal.QRDotVM
open SchurFormal.QRCoefficientVM SchurFormal.QRAxpyVM SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000

@[expose] def ApplyDisjoint (a b : FiniteBlock applyShape) : Prop :=
  ∀ i j,a.labels i≠b.labels j

theorem applyBlocks_pairwise : applyBlocks.Pairwise ApplyDisjoint := by
  have h5 : [applyCopy].Pairwise ApplyDisjoint := by
    simp
  have h4 : [applyAxpy,applyCopy].Pairwise ApplyDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl
      · exact labelOffset_ne 250 320 (by decide) (by decide) (by decide)
    · exact h5
  have h3 : [applyCoefficient,applyAxpy,applyCopy].Pairwise ApplyDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl
      · exact labelOffset_ne 220 250 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 220 320 (by decide) (by decide) (by decide)
    · exact h4
  have h2 : [applyDot,applyCoefficient,applyAxpy,applyCopy].Pairwise ApplyDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact labelOffset_ne 130 220 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 130 250 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 130 320 (by decide) (by decide) (by decide)
    · exact h3
  have h1 : [applyReverseY,applyDot,applyCoefficient,applyAxpy,applyCopy].Pairwise ApplyDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact labelOffset_ne 70 130 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 70 220 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 70 250 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 70 320 (by decide) (by decide) (by decide)
    · exact h2
  have h0 : [applyReverseW,applyReverseY,applyDot,applyCoefficient,applyAxpy,applyCopy].Pairwise ApplyDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact labelOffset_ne 20 70 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 130 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 220 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 250 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 20 320 (by decide) (by decide) (by decide)
    · exact h1
  exact h0

theorem apply_prefix_disjoint
    (before after : List (FiniteBlock applyShape)) (b : FiniteBlock applyShape)
    (heq : applyBlocks=before++b::after) :
    ∀ a∈before,∀ i j,a.labels i≠b.labels j := by
  have h := applyBlocks_pairwise
  rw [heq] at h
  have hc := (List.pairwise_append.mp h).2.2
  intro a ha i j
  exact hc a ha b (by simp) i j

@[expose] def applyReverseWEmbedding (fallback : Fin 401 → ShapeCode applyShape) :
    SubroutineEmbedding reverseProgram (linkedProgram applyShape applyConstants fallback applyBlocks) := by
  exact @finiteBlockEmbedding applyShape applyConstants fallback
    [] [applyReverseY,applyDot,applyCoefficient,applyAxpy,applyCopy] applyReverseW
    (by intro i;fin_cases i <;> rfl)
    (apply_prefix_disjoint [] [applyReverseY,applyDot,applyCoefficient,applyAxpy,applyCopy] applyReverseW rfl)

@[expose] def applyReverseYEmbedding (fallback : Fin 401 → ShapeCode applyShape) :
    SubroutineEmbedding reverseProgram (linkedProgram applyShape applyConstants fallback applyBlocks) := by
  exact @finiteBlockEmbedding applyShape applyConstants fallback
    [applyReverseW] [applyDot,applyCoefficient,applyAxpy,applyCopy] applyReverseY
    (by intro i;fin_cases i <;> rfl)
    (apply_prefix_disjoint [applyReverseW] [applyDot,applyCoefficient,applyAxpy,applyCopy] applyReverseY rfl)

@[expose] def applyDotEmbedding (fallback : Fin 401 → ShapeCode applyShape) :
    SubroutineEmbedding dotProgram (linkedProgram applyShape applyConstants fallback applyBlocks) := by
  exact @finiteBlockEmbedding applyShape applyConstants fallback
    [applyReverseW,applyReverseY] [applyCoefficient,applyAxpy,applyCopy] applyDot
    (by intro i;fin_cases i <;> rfl)
    (apply_prefix_disjoint [applyReverseW,applyReverseY] [applyCoefficient,applyAxpy,applyCopy] applyDot rfl)

@[expose] def applyCoefficientEmbedding (fallback : Fin 401 → ShapeCode applyShape) :
    SubroutineEmbedding coefficientProgram (linkedProgram applyShape applyConstants fallback applyBlocks) := by
  exact @finiteBlockEmbedding applyShape applyConstants fallback
    [applyReverseW,applyReverseY,applyDot] [applyAxpy,applyCopy] applyCoefficient
    (by intro i;exact Fin.elim0 i)
    (apply_prefix_disjoint [applyReverseW,applyReverseY,applyDot] [applyAxpy,applyCopy] applyCoefficient rfl)

@[expose] def applyAxpyEmbedding (fallback : Fin 401 → ShapeCode applyShape) :
    SubroutineEmbedding axpyProgram (linkedProgram applyShape applyConstants fallback applyBlocks) := by
  exact @finiteBlockEmbedding applyShape applyConstants fallback
    [applyReverseW,applyReverseY,applyDot,applyCoefficient] [applyCopy] applyAxpy
    (by intro i;fin_cases i <;> rfl)
    (apply_prefix_disjoint [applyReverseW,applyReverseY,applyDot,applyCoefficient] [applyCopy] applyAxpy rfl)

@[expose] def applyCopyEmbedding (fallback : Fin 401 → ShapeCode applyShape) :
    SubroutineEmbedding copyProgram (linkedProgram applyShape applyConstants fallback applyBlocks) := by
  exact @finiteBlockEmbedding applyShape applyConstants fallback
    [applyReverseW,applyReverseY,applyDot,applyCoefficient,applyAxpy] [] applyCopy
    (by intro i;fin_cases i <;> rfl)
    (apply_prefix_disjoint [applyReverseW,applyReverseY,applyDot,applyCoefficient,applyAxpy] [] applyCopy rfl)

theorem apply_linkedCode_uncovered
    (fallback : Fin 401 → ShapeCode applyShape) (bs : List (FiniteBlock applyShape))
    (pc : Fin 401) (h : ∀ b∈bs,∀ i,b.labels i≠pc) :
    linkedCode fallback bs pc=fallback pc := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hn := blockCodeAt_none b pc (fun i => h b (by simp) i)
    simp only [linkedCode,hn,Option.getD_none]
    exact ih (fun c hc i => h c (by simp [hc]) i)

@[expose] def ApplyControl (pc : Fin 401) : Prop :=
  pc.val<20 ∨ (46≤pc.val ∧ pc.val<70) ∨ (96≤pc.val ∧ pc.val<130) ∨
  (211≤pc.val ∧ pc.val<220) ∨ (223≤pc.val ∧ pc.val<250) ∨
  (291≤pc.val ∧ pc.val<320) ∨ 361≤pc.val

theorem apply_control_code (pc : Fin 401) (h : ApplyControl pc) :
    applyProgram.code pc=applyFallback pc := by
  apply apply_linkedCode_uncovered
  intro b hb i
  simp only [applyBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · apply Fin.ne_of_val_ne
    change 20+i.val≠pc.val
    have hi := i.isLt
    change i.val<26 at hi
    unfold ApplyControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 70+i.val≠pc.val
    have hi := i.isLt
    change i.val<26 at hi
    unfold ApplyControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 130+i.val≠pc.val
    have hi := i.isLt
    change i.val<81 at hi
    unfold ApplyControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 220+i.val≠pc.val
    have hi := i.isLt
    change i.val<3 at hi
    unfold ApplyControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 250+i.val≠pc.val
    have hi := i.isLt
    change i.val<41 at hi
    unfold ApplyControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 320+i.val≠pc.val
    have hi := i.isLt
    change i.val<41 at hi
    unfold ApplyControl at h
    omega

theorem apply_return_code
    (before after : List (FiniteBlock applyShape)) (b : FiniteBlock applyShape)
    (heq : applyBlocks=before++b::after) :
    applyProgram.code (b.labels b.returnLabel)=.jump b.continuation := by
  change linkedCode applyFallback applyBlocks (b.labels b.returnLabel)=_
  rw [heq]
  exact linkedCode_return applyFallback before after b (apply_prefix_disjoint before after b heq)

end SchurFormal.QRApplyVM
