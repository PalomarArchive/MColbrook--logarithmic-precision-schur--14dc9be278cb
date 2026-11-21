module
public import Schur.QRTriangularMaskProgram

public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational SchurFormal.FillVM SchurFormal.MaskVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def TriMaskDisjoint (a b : FiniteBlock triMaskShape) : Prop :=
  ∀ i j,a.labels i≠b.labels j

theorem triMaskBlocks_pairwise : triMaskBlocks.Pairwise TriMaskDisjoint := by
  have h1 : [triMaskOne,triMaskCore].Pairwise TriMaskDisjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl
      exact labelOffset_ne 50 80 (by decide) (by decide) (by decide)
    · simp
  apply List.pairwise_cons.mpr
  constructor
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact labelOffset_ne 20 50 (by decide) (by decide) (by decide)
    · exact labelOffset_ne 20 80 (by decide) (by decide) (by decide)
  · exact h1

theorem triMask_prefix_disjoint
    (before after : List (FiniteBlock triMaskShape)) (b : FiniteBlock triMaskShape)
    (heq : triMaskBlocks=before++b::after) :
    ∀ a∈before,∀ i j,a.labels i≠b.labels j := by
  have h := triMaskBlocks_pairwise
  rw [heq] at h
  have hc := (List.pairwise_append.mp h).2.2
  intro a ha i j
  exact hc a ha b (by simp) i j

@[expose] def triMaskZeroEmbedding (fallback : Fin 151 → ShapeCode triMaskShape) :
    SubroutineEmbedding fillProgram (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks) := by
  exact @finiteBlockEmbedding triMaskShape triMaskConstants fallback [] [triMaskOne,triMaskCore] triMaskZero
    (by intro i;fin_cases i <;> rfl)
    (triMask_prefix_disjoint [] [triMaskOne,triMaskCore] triMaskZero rfl)

@[expose] def triMaskOneEmbedding (fallback : Fin 151 → ShapeCode triMaskShape) :
    SubroutineEmbedding fillProgram (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks) := by
  exact @finiteBlockEmbedding triMaskShape triMaskConstants fallback [triMaskZero] [triMaskCore] triMaskOne
    (by intro i;fin_cases i <;> rfl)
    (triMask_prefix_disjoint [triMaskZero] [triMaskCore] triMaskOne rfl)

@[expose] def triMaskCoreEmbedding (fallback : Fin 151 → ShapeCode triMaskShape) :
    SubroutineEmbedding maskProgram (linkedProgram triMaskShape triMaskConstants fallback triMaskBlocks) := by
  exact @finiteBlockEmbedding triMaskShape triMaskConstants fallback [triMaskZero,triMaskOne] [] triMaskCore
    (by intro i;fin_cases i <;> rfl)
    (triMask_prefix_disjoint [triMaskZero,triMaskOne] [] triMaskCore rfl)

theorem triMask_linkedCode_uncovered
    (fallback : Fin 151 → ShapeCode triMaskShape) (bs : List (FiniteBlock triMaskShape))
    (pc : Fin 151) (h : ∀ b∈bs,∀ i,b.labels i≠pc) :
    linkedCode fallback bs pc=fallback pc := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hn := blockCodeAt_none b pc (fun i => h b (by simp) i)
    simp only [linkedCode,hn,Option.getD_none]
    exact ih (fun c hc i => h c (by simp [hc]) i)

@[expose] def TriMaskControl (pc : Fin 151) : Prop :=
  pc.val<20 ∨ (31≤pc.val ∧ pc.val<50) ∨ (61≤pc.val ∧ pc.val<80) ∨ 131≤pc.val

theorem triMask_control_code (pc : Fin 151) (h : TriMaskControl pc) :
    triMaskProgram.code pc=triMaskFallback pc := by
  apply triMask_linkedCode_uncovered
  intro b hb i
  simp only [triMaskBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl
  · apply Fin.ne_of_val_ne
    change 20+i.val≠pc.val
    have hi := i.isLt
    change i.val<11 at hi
    unfold TriMaskControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 50+i.val≠pc.val
    have hi := i.isLt
    change i.val<11 at hi
    unfold TriMaskControl at h
    omega
  · apply Fin.ne_of_val_ne
    change 80+i.val≠pc.val
    have hi := i.isLt
    change i.val<51 at hi
    unfold TriMaskControl at h
    omega

theorem triMask_return_code
    (before after : List (FiniteBlock triMaskShape)) (b : FiniteBlock triMaskShape)
    (heq : triMaskBlocks=before++b::after) :
    triMaskProgram.code (b.labels b.returnLabel)=.jump b.continuation := by
  change linkedCode triMaskFallback triMaskBlocks (b.labels b.returnLabel)=_
  rw [heq]
  exact linkedCode_return triMaskFallback before after b (triMask_prefix_disjoint before after b heq)

end SchurFormal.QRTriMaskVM
