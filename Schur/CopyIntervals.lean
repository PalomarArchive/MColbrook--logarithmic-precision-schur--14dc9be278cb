module
public import Schur.CopyMemory
public section
namespace SchurFormal.CopyVM
set_option backward.isDefEq.respectTransparency false

theorem targetAddress_lt_end (c : Config) (i j : ℕ) (e : Fin 2)
    (hi : i < c.rows) (hj : j < c.cols)
    (hstride : c.targetCol+c.cols ≤ c.targetStride) :
    targetAddress c i j+e.val < c.target+2*c.targetStride*(c.targetRow+c.rows) := by
  let r : Config := {c with
    source := c.target
    sourceStride := c.targetStride
    sourceRow := c.targetRow
    sourceCol := c.targetCol}
  exact sourceAddress_lt_end r i j e hi hj hstride

theorem separated_of_target_before_source (c : Config)
    (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hsep : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ c.source) : Separated c := by
  intro i hi j hj u hu v hv e f
  have hdst := targetAddress_lt_end c i j f hi hj hstride
  have hsrc : c.source ≤ sourceAddress c u v+e.val := by
    dsimp [sourceAddress,MultiplyVM.address]
    omega
  omega

theorem separated_of_disjoint_intervals (c : Config)
    (hsource : c.sourceCol+c.cols ≤ c.sourceStride)
    (htarget : c.targetCol+c.cols ≤ c.targetStride)
    (hsep : c.source+2*c.sourceStride*(c.sourceRow+c.rows) ≤ c.target ∨
      c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ c.source) : Separated c := by
  rcases hsep with hleft|hright
  · exact separated_of_source_before_target c hsource hleft
  · exact separated_of_target_before_source c htarget hright
end SchurFormal.CopyVM
