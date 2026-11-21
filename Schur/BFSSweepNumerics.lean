module
public import Schur.SubdivisionAlgorithm
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

/-- Finite-kernel domains needed by a whole level. The requested schedule
supplies these inequalities before the BFS controller is entered. -/
structure SweepNumerics (p : Controls) (n : ℕ) : Prop where
  precision : 2 ≤ p.b
  small : (n:ℝ)*roundingUnit p.b ≤ 1/128
  decode : 2*n+1<2^p.b
  endpoint : 1 ≤ p.ell
  uniform : p.ell ≤ p.wordWidth
  word : p.wordWidth ≤ p.b
  series : 1 ≤ p.seriesCount
  scaled : roundingUnit p.b*((p.seriesCount:ℝ)+1)^2 ≤ 1/(2:ℝ)^60

theorem SweepNumerics.block (p : Controls) (n m : ℕ) (h : SweepNumerics p n) (hmn : m ≤ n) :
    (m:ℝ)*roundingUnit p.b ≤ 1/128 ∧ 2*m+1<2^p.b := by
  have hu : 0 ≤ roundingUnit p.b := by unfold roundingUnit;positivity
  have hmnR : (m:ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨(mul_le_mul_of_nonneg_right hmnR hu).trans h.small,by have hd:=h.decode;omega⟩

end SchurFormal.BFSLevelVM
