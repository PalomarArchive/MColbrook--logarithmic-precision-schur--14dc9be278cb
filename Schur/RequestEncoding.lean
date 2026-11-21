module

public import Schur.Model
public import Schur.DyadicRequests

/-! Bridge from real requests to the natural exponents accepted by the machine.
This proves coverage of the interface, not the finite program's selector. -/

public section

namespace SchurFormal

theorem requestEncoding_exists (x : ℝ) (hx : 0 < x) (hxhalf : x < 1 / 2) :
    ∃ k : ℕ, RequestEncoding x k := by
  obtain ⟨e, heLower, heUpper⟩ := exists_dyadicRequest x hx
  have heNegative : e < 0 := by
    by_contra h
    have heNonneg : 0 ≤ e := le_of_not_gt h
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ e :=
      one_le_zpow₀ (by norm_num) heNonneg
    linarith
  refine ⟨(-e).toNat, ?_⟩
  have heEq : -(((-e).toNat : ℕ) : ℤ) = e := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -e)]
    omega
  simpa only [RequestEncoding, dyadicValue, heEq] using And.intro heLower heUpper

theorem requestCoverage : RequestCoverage := by
  exact requestEncoding_exists

theorem requestEncoding_pos (x : ℝ) (k : ℕ) (h : RequestEncoding x k) :
    0 < dyadicValue k := by
  exact zpow_pos (by norm_num) _

theorem requestEncoding_ne_zero (x : ℝ) (k : ℕ) (h : RequestEncoding x k) :
    dyadicValue k ≠ 0 := ne_of_gt (requestEncoding_pos x k h)

end SchurFormal
