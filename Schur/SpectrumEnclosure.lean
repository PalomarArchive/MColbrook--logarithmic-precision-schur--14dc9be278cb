module

public import Schur.MatrixNewton
public import Schur.ResolventPerturbation
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! Spectral enclosure on the manuscript's perturbation ball.
The nearby matrix is arbitrary. In particular no diagonalisation of it is assumed. -/

public section

namespace SchurFormal.MatrixNewton

theorem matrixNewton_nearby_exterior_resolvent {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : spectralNorm (W - (matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1 / (4 * K * scalarOrbitBound R0 a))
    (z : ℂ) (hz : outsideOrbitRectangles (scalarOrbitBound R0 a) z) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W) ∧
      spectralNorm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - W)⁻¹) ≤
        4 * K * scalarOrbitBound R0 a := by
  obtain ⟨hu, hb⟩ := matrixNewton_reference_resolvent V lam R0 a K
    hR ha ha1 hlamNorm hlamRe hV j z hz
  exact resolventNearbyBound hn _ W z K (scalarOrbitBound R0 a)
    (by linarith) (scalarOrbitBound_pos R0 a hR ha) hu hb hW

/-- Every spectral point of a nearby matrix lies in one of the two open
reference rectangles. This follows from exterior invertibility, without a
continuity-of-roots or homotopy argument. -/
theorem matrixNewton_nearby_spectrum_enclosure {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : spectralNorm (W - (matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1 / (4 * K * scalarOrbitBound R0 a))
    (z : ℂ) (hz : z ∈ spectrum ℂ W) :
    1 / (2 * scalarOrbitBound R0 a) < |z.re| ∧
      |z.re| < 2 * scalarOrbitBound R0 a ∧
      |z.im| < 2 * scalarOrbitBound R0 a := by
  have hout : ¬ outsideOrbitRectangles (scalarOrbitBound R0 a) z := by
    intro he
    have hu := (matrixNewton_nearby_exterior_resolvent hn V lam R0 a K
      hR ha ha1 hK hlamNorm hlamRe hV j W hW z he).1
    have hnot : z ∉ spectrum ℂ W := spectrum.notMem_iff.mpr (by
      simpa only [Algebra.algebraMap_eq_smul_one] using hu)
    exact hnot hz
  exact ⟨lt_of_not_ge (fun h => hout (Or.inl h)),
    lt_of_not_ge (fun h => hout (Or.inr (Or.inl h))),
    lt_of_not_ge (fun h => hout (Or.inr (Or.inr h)))⟩

theorem matrixNewton_nearby_isUnit {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : spectralNorm (W - (matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1 / (4 * K * scalarOrbitBound R0 a)) : IsUnit W := by
  have hB := scalarOrbitBound_pos R0 a hR ha
  have he : outsideOrbitRectangles (scalarOrbitBound R0 a) 0 := by
    apply Or.inl
    simp only [Complex.zero_re, abs_zero]
    positivity
  have hu := (matrixNewton_nearby_exterior_resolvent hn V lam R0 a K
    hR ha ha1 hK hlamNorm hlamRe hV j W hW 0 he).1
  simpa only [zero_smul, zero_sub, IsUnit.neg_iff] using hu

end SchurFormal.MatrixNewton
