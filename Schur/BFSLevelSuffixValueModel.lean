module
public import Schur.BFSLevelSuffixLayout
public import Schur.BFSLevelSuffixGuardStage
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def SuffixMatrixModel (p : SuffixData) (memory : ℕ → BinaryFloat)
    (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ) : Prop :=
  ∀i,MultiplyVM.memoryMatrix p.n (suffixBase p i) memory=view i

theorem suffix_model_after_store (p : SuffixData) (layout : SuffixLayout p)
    (before after : ℕ → BinaryFloat) (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ)
    (out : SuffixBuffer) (C : Matrix (Fin p.n) (Fin p.n) ℂ)
    (h : SuffixMatrixModel p before view)
    (hvalue : MultiplyVM.memoryMatrix p.n (suffixBase p out) after=C)
    (hout : ∀a,a<suffixBase p out ∨ suffixBase p out+2*p.n*p.n≤a → after a=before a) :
    SuffixMatrixModel p after (Function.update view out C) := by
  intro i
  by_cases hi : i=out
  · subst i
    simpa using hvalue
  · rw [Function.update_of_ne hi]
    exact (suffix_matrix_interval_frame before after _ _ (layout.disjoint i out hi) hout).trans (h i)

theorem suffix_model_after_guard (p : SuffixData) (layout : SuffixLayout p)
    (before after : ℕ → BinaryFloat) (view : SuffixBuffer → Matrix (Fin p.n) (Fin p.n) ℂ)
    (h : SuffixMatrixModel p before view)
    (hout : ∀a,a≠p.scratch → after a=before a) : SuffixMatrixModel p after view := by
  intro i
  exact (suffix_matrix_scratch_frame before after _ _ (layout.scratch i) hout).trans (h i)

theorem suffix_markers_after_guard (p : SuffixData) (layout : SuffixLayout p)
    (before after : ℕ → BinaryFloat) (hout : ∀a,a≠p.scratch → after a=before a) :
    ∀j,j<p.n → after (p.markers+j)=before (p.markers+j) := by
  intro j hj
  exact hout _ (by have h:=layout.markerScratch;omega)

end SchurFormal.BFSLevelVM
