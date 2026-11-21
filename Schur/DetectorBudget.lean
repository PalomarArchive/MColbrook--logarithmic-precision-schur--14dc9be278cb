module
public import Schur.ConfidenceSchedule
public section
namespace SchurFormal
open MeasureTheory
set_option autoImplicit false

/-- Alternative ledger for the independently proved detector constant 1/384.
The gap term is four times the manuscript's intermediate estimate. -/
@[expose] noncomputable def detectorFailureBound
    (n gamma t r a eta h M s : ℝ) : ℝ :=
  9*n^3/(gamma^2*t^2) + 2304*t^8*r^6*n^8/gamma^8 +
    6*n^3*a + (4*n*eta/h + 4*n/M) + n^3*s^2

theorem detector_gapBudget_le (n gamma beta t r : ℝ)
    (hn : 0 < n) (hg : 0 < gamma) (ht : 0 < t)
    (hr : r^6 ≤ beta*gamma^8/(576*t^8*n^8)) :
    2304*t^8*r^6*n^8/gamma^8 ≤ 4*beta := by
  have h := gapBudget_le n gamma beta t r hn hg ht hr
  have heq : 2304*t^8*r^6*n^8/gamma^8 =
      4*(576*t^8*r^6*n^8/gamma^8) := by ring
  rw [heq]
  linarith

theorem detector_ledger_le (p c g a grid range : ℝ)
    (hc : c ≤ p/8) (hg : g ≤ 4*(p/8)) (ha : a ≤ 3*(p/8)/4)
    (hgrid : grid ≤ p/8) (hrange : range ≤ p/8) :
    c+g+a+grid+range ≤ 31*p/32 := by linarith

theorem detector_ledger_lt (p : ℝ) (hp : 0 < p) : 31*p/32 < p := by linarith

theorem concreteDetectorFailureBound (n : ℕ) (hn : 0 < n)
    (gamma h p : ℝ) (hg : 0 < gamma) (hh : 0 < h) (hp : 0 < p) :
    detectorFailureBound (n : ℝ) gamma
      (confidenceCondition n gamma (p/8)) (confidenceGap n gamma (p/8))
      (confidenceEndpoint n (p/8)) (h*(p/8)/(8*(n : ℝ))) h
      (confidenceMesh n (p/8)) (confidenceRange n (p/8)) ≤ 31*p/32 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb : 0 < p/8 := by positivity
  have ht : 0 < confidenceCondition n gamma (p/8) := dyadicRootUp_pos _ _
  have hm : 0 < confidenceMesh n (p/8) := dyadicRootUp_pos _ _
  exact detector_ledger_le p _ _ _ _ _
    (conditionBudget_le _ _ _ _ hg hb ht
      (confidenceCondition_sufficient n hn gamma _ hg hb))
    (detector_gapBudget_le _ _ _ _ _ hnR hg ht
      (confidenceGap_sufficient n hn gamma _ hg hb))
    (samplerBudget_le_three_quarters _ _ _ hnR
      (confidenceEndpoint_le n hn _ hb))
    (gridBudget_le _ _ _ _ _ hnR hh hm hb rfl
      (confidenceMesh_sufficient n hn _ hb))
    (rangeBudget_le _ _ _ hnR (confidenceRange_sufficient n hn _ hb))

theorem detector_measure_five (Omega : Type*) [MeasurableSpace Omega]
    (mu : Measure Omega) (A B C D E : Set Omega) (p : ℝ) (hp : 0 < p)
    (hA : mu A ≤ ENNReal.ofReal (p/8))
    (hB : mu B ≤ ENNReal.ofReal (4*(p/8)))
    (hC : mu C ≤ ENNReal.ofReal (3*(p/8)/4))
    (hD : mu D ≤ ENNReal.ofReal (p/8))
    (hE : mu E ≤ ENNReal.ofReal (p/8)) :
    mu ((((A ∪ B) ∪ C) ∪ D) ∪ E) ≤ ENNReal.ofReal (31*p/32) := by
  have hsum : ENNReal.ofReal (p/8) + ENNReal.ofReal (4*(p/8)) +
      ENNReal.ofReal (3*(p/8)/4) + ENNReal.ofReal (p/8) +
      ENNReal.ofReal (p/8) = ENNReal.ofReal (31*p/32) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ ≤ mu A + mu B + mu C + mu D + mu E := measure_five_union_le mu A B C D E
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hE
    _ = _ := hsum

end SchurFormal
