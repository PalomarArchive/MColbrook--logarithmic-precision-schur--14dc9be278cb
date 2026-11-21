module

public import Schur.ScalarCount
public import Schur.SpectralNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NoncommRing

/-! Exact Newton iteration on a matrix with a separated diagonalisation.
The matrix inverse below is the actual nonsingular inverse, not an oracle.
The reference sign acts by the scalar half-plane signs in the given basis.
No floating-point stability or uniform perturbation estimate is assumed here. -/

public section

open scoped Matrix.Norms.L2Operator

namespace SchurFormal.MatrixNewton

@[expose] noncomputable def similarDiagonal {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
    ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)

@[expose] noncomputable def matrixNewton {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (X + X⁻¹)

@[expose] noncomputable def referenceSign {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  similarDiagonal V (fun i => if 0 < (lam i).re then 1 else -1)

theorem unit_matrix_inv {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ =
      ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
  apply Matrix.inv_eq_left_inv
  exact V.inv_val

theorem similarDiagonal_mul {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam μ : Fin n → ℂ) :
    similarDiagonal V lam * similarDiagonal V μ =
      similarDiagonal V (fun i => lam i * μ i) := by
  have hcancel :
      (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
        (V : Matrix (Fin n) (Fin n) ℂ)) = 1 := V.inv_val
  dsimp [similarDiagonal]
  calc
    _ = ((V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam) *
        (((((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
          (V : Matrix (Fin n) (Fin n) ℂ))) *
          (Matrix.diagonal μ *
            ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))) := by
      noncomm_ring
    _ = (V : Matrix (Fin n) (Fin n) ℂ) * (Matrix.diagonal lam * Matrix.diagonal μ) *
        ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hcancel]
      simp only [one_mul]
      noncomm_ring
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

theorem similarDiagonal_one {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    similarDiagonal V (fun _ => 1) = 1 := by
  dsimp [similarDiagonal]
  rw [mul_one]
  exact V.val_inv

theorem similarDiagonal_add {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam μ : Fin n → ℂ) :
    similarDiagonal V (fun i => lam i + μ i) =
      similarDiagonal V lam + similarDiagonal V μ := by
  dsimp [similarDiagonal]
  rw [← Matrix.diagonal_add, mul_add, add_mul]

theorem similarDiagonal_sub {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam μ : Fin n → ℂ) :
    similarDiagonal V (fun i => lam i - μ i) =
      similarDiagonal V lam - similarDiagonal V μ := by
  dsimp [similarDiagonal]
  rw [← Matrix.diagonal_sub, mul_sub, sub_mul]

theorem similarDiagonal_smul {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (c : ℂ) (lam : Fin n → ℂ) :
    similarDiagonal V (fun i => c * lam i) = c • similarDiagonal V lam := by
  have hd : Matrix.diagonal (fun i => c * lam i) = c • Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply, smul_eq_mul]
    · simp [Matrix.diagonal_apply, hij]
  dsimp [similarDiagonal]
  rw [hd]
  simp only [mul_smul_comm, smul_mul_assoc]

theorem similarDiagonal_inv {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam : Fin n → ℂ) (hlam : ∀ i, lam i ≠ 0) :
    (similarDiagonal V lam)⁻¹ = similarDiagonal V (fun i => (lam i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [similarDiagonal_mul]
  have hp : (fun i => (lam i)⁻¹ * lam i) = (fun _ => (1 : ℂ)) := by
    funext i
    exact inv_mul_cancel₀ (hlam i)
  rw [hp, similarDiagonal_one]

theorem similarDiagonal_isUnit {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam : Fin n → ℂ) (hlam : ∀ i, lam i ≠ 0) : IsUnit (similarDiagonal V lam) := by
  have hleft : similarDiagonal V (fun i => (lam i)⁻¹) * similarDiagonal V lam = 1 := by
    rw [similarDiagonal_mul]
    have hp : (fun i => (lam i)⁻¹ * lam i) = (fun _ => (1 : ℂ)) := by
      funext i
      exact inv_mul_cancel₀ (hlam i)
    rw [hp, similarDiagonal_one]
  have hright : similarDiagonal V lam * similarDiagonal V (fun i => (lam i)⁻¹) = 1 := by
    rw [similarDiagonal_mul]
    have hp : (fun i => lam i * (lam i)⁻¹) = (fun _ => (1 : ℂ)) := by
      funext i
      exact mul_inv_cancel₀ (hlam i)
    rw [hp, similarDiagonal_one]
  exact ⟨⟨similarDiagonal V lam, similarDiagonal V (fun i => (lam i)⁻¹), hright, hleft⟩, rfl⟩

theorem matrixNewton_similarDiagonal {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam : Fin n → ℂ) (hlam : ∀ i, lam i ≠ 0) :
    matrixNewton (similarDiagonal V lam) =
      similarDiagonal V (fun i => scalarNewton (lam i)) := by
  unfold matrixNewton
  rw [similarDiagonal_inv V lam hlam, ← similarDiagonal_add, ← similarDiagonal_smul]
  congr 1
  funext i
  dsimp [scalarNewton]
  ring

theorem scalarOrbit_ne_zero (z : ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ |z.re|) (j : ℕ) :
    (scalarNewton^[j]) z ≠ 0 := by
  have h := (scalarOrbit z R0 a hR ha ha1 hzNorm hzRe j).2.2
  have hb : 0 < (scalarOrbitBound R0 a)⁻¹ := inv_pos.mpr (scalarOrbitBound_pos R0 a hR ha)
  intro hz
  simp only [hz, Complex.zero_re, abs_zero] at h
  linarith

theorem matrixNewton_iterate_diagonalization {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|) (j : ℕ) :
    (matrixNewton^[j]) (similarDiagonal V lam) =
      similarDiagonal V (fun i => (scalarNewton^[j]) (lam i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih,
      matrixNewton_similarDiagonal V (fun i => (scalarNewton^[j]) (lam i))
        (fun i => scalarOrbit_ne_zero (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j)]
    congr 1
    funext i
    rw [Function.iterate_succ_apply']

theorem matrixNewton_iterate_isUnit {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|) (j : ℕ) :
    IsUnit ((matrixNewton^[j]) (similarDiagonal V lam)) := by
  rw [matrixNewton_iterate_diagonalization V lam R0 a hR ha ha1 hlamNorm hlamRe j]
  exact similarDiagonal_isUnit V _
    (fun i => scalarOrbit_ne_zero (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j)

theorem spectralNorm_diagonal_le {n : ℕ} (lam : Fin n → ℂ) (d : ℝ)
    (hd : 0 ≤ d) (hlam : ∀ i, ‖lam i‖ ≤ d) :
    spectralNorm (Matrix.diagonal lam) ≤ d := by
  rw [spectralNorm_eq_l2_opNorm, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hd).mpr hlam

theorem spectralNorm_similarDiagonal_le {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (K d : ℝ)
    (hd : 0 ≤ d)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (hlam : ∀ i, ‖lam i‖ ≤ d) :
    spectralNorm (similarDiagonal V lam) ≤ K * d := by
  rw [unit_matrix_inv] at hV
  have hleft := spectralNorm_nonneg (V : Matrix (Fin n) (Fin n) ℂ)
  have hright := spectralNorm_nonneg
    (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))
  have hdiag := spectralNorm_diagonal_le lam d hd hlam
  dsimp [similarDiagonal]
  calc
    _ ≤ spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam) *
        spectralNorm (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) :=
      spectralNorm_mul_le _ _
    _ ≤ (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm (Matrix.diagonal lam)) *
        spectralNorm (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) :=
      mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) hright
    _ ≤ (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) * d) *
        spectralNorm (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag hleft) hright
    _ ≤ K * d := by
      have h := mul_le_mul_of_nonneg_right hV hd
      nlinarith

/-- Exact matrix sign convergence at the manuscript's prescribed fixed count. -/
theorem matrixNewton_prescribed_count {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K ε : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K) :
    spectralNorm
      ((matrixNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)])
        (similarDiagonal V lam) - referenceSign V lam) ≤ ε / 4 := by
  rw [matrixNewton_iterate_diagonalization V lam R0 a hR ha ha1 hlamNorm hlamRe]
  unfold referenceSign
  rw [← similarDiagonal_sub]
  have hK0 : 0 < K := by linarith
  have he := spectralNorm_similarDiagonal_le V _ K (ε / (4 * K)) (by positivity) hV
    (fun i => scalarNewton_prescribed_count (lam i) R0 a K ε
      hR ha ha1 hK hε hε1 (hlamNorm i) (hlamRe i))
  have hcancel : K * (ε / (4 * K)) = ε / 4 := by
    field_simp [ne_of_gt hK0]
    <;> ring
  simpa only [hcancel] using he

theorem scalarOrbit_inverse_norm_le (z : ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ |z.re|) (j : ℕ) :
    ‖((scalarNewton^[j]) z)⁻¹‖ ≤ scalarOrbitBound R0 a := by
  have hB := scalarOrbitBound_pos R0 a hR ha
  have hlo : (scalarOrbitBound R0 a)⁻¹ ≤ ‖(scalarNewton^[j]) z‖ :=
    (scalarOrbit z R0 a hR ha ha1 hzNorm hzRe j).2.2.trans
      (Complex.abs_re_le_norm _)
  have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
    (inv_pos.mpr hB) hlo
  simpa only [one_div, inv_inv, norm_inv] using h

theorem matrixNewton_iterate_norms {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K) (j : ℕ) :
    spectralNorm ((matrixNewton^[j]) (similarDiagonal V lam)) ≤
        K * scalarOrbitBound R0 a ∧
      spectralNorm (((matrixNewton^[j]) (similarDiagonal V lam))⁻¹) ≤
        K * scalarOrbitBound R0 a := by
  rw [matrixNewton_iterate_diagonalization V lam R0 a hR ha ha1 hlamNorm hlamRe j]
  have hB := (scalarOrbitBound_pos R0 a hR ha).le
  constructor
  · exact spectralNorm_similarDiagonal_le V _ K _ hB hV
      (fun i => (scalarOrbit (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j).2.1)
  · rw [similarDiagonal_inv V _
      (fun i => scalarOrbit_ne_zero (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j)]
    exact spectralNorm_similarDiagonal_le V _ K _ hB hV
      (fun i => scalarOrbit_inverse_norm_le (lam i) R0 a hR ha ha1
        (hlamNorm i) (hlamRe i) j)

theorem similarDiagonal_scalar_sub {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (z : ℂ) :
    z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam =
      similarDiagonal V (fun i => z - lam i) := by
  have hz : similarDiagonal V (fun _ => z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [mul_one, similarDiagonal_one] using
      (similarDiagonal_smul V z (fun _ => 1))
  rw [← hz, ← similarDiagonal_sub]

/-- The complement of the two open rectangles used for the sign contour. -/
@[expose] def outsideOrbitRectangles (B : ℝ) (z : ℂ) : Prop :=
  |z.re| ≤ 1 / (2 * B) ∨ 2 * B ≤ |z.re| ∨ 2 * B ≤ |z.im|

/-- Every point outside the reference rectangles is separated from each
reference eigenvalue by the same distance as the contour itself. -/
theorem outsideOrbitRectangles_distance (B : ℝ) (z μ : ℂ) (hB : 4 ≤ B)
    (hμNorm : ‖μ‖ ≤ B) (hμRe : B⁻¹ ≤ |μ.re|)
    (hz : outsideOrbitRectangles B z) : 1 / (2 * B) ≤ ‖z - μ‖ := by
  have hB0 : 0 < B := by linarith
  have hhalf : 0 < 1 / (2 * B) := by positivity
  have hhalfB : 1 / (2 * B) ≤ B := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr
    nlinarith
  have hdouble : B⁻¹ = 2 * (1 / (2 * B)) := by field_simp
  have hμre : |μ.re| ≤ B := (Complex.abs_re_le_norm μ).trans hμNorm
  have hμim : |μ.im| ≤ B := (Complex.abs_im_le_norm μ).trans hμNorm
  have hzre : |z.re| ≤ ‖z - μ‖ + |μ.re| := by
    have ht := norm_add_le (z.re - μ.re) μ.re
    have hn : |z.re - μ.re| ≤ ‖z - μ‖ := Complex.abs_re_le_norm (z - μ)
    simp only [sub_add_cancel, Real.norm_eq_abs] at ht
    linarith
  have hzim : |z.im| ≤ ‖z - μ‖ + |μ.im| := by
    have ht := norm_add_le (z.im - μ.im) μ.im
    have hn : |z.im - μ.im| ≤ ‖z - μ‖ := Complex.abs_im_le_norm (z - μ)
    simp only [sub_add_cancel, Real.norm_eq_abs] at ht
    linarith
  rcases hz with hz | hz | hz
  · have ht := norm_add_le (μ.re - z.re) z.re
    have hn : |μ.re - z.re| ≤ ‖z - μ‖ := by
      simpa only [Complex.sub_re, abs_sub_comm] using (Complex.abs_re_le_norm (z - μ))
    simp only [sub_add_cancel, Real.norm_eq_abs] at ht
    rw [hdouble] at hμRe
    linarith
  · linarith
  · linarith

/-- The reference resolvent estimate holds on the whole exterior of the
two open rectangles, and hence on their boundaries. -/
theorem matrixNewton_reference_resolvent {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (z : ℂ) (hz : outsideOrbitRectangles (scalarOrbitBound R0 a) z) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (matrixNewton^[j]) (similarDiagonal V lam)) ∧
    spectralNorm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (matrixNewton^[j]) (similarDiagonal V lam))⁻¹) ≤
        2 * K * scalarOrbitBound R0 a := by
  let B := scalarOrbitBound R0 a
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hB4 : 4 ≤ B := scalarOrbitBound_ge_four R0 a hR ha ha1
  have hd : ∀ i, 1 / (2 * B) ≤ ‖z - (scalarNewton^[j]) (lam i)‖ := by
    intro i
    have hs := scalarOrbit (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j
    exact outsideOrbitRectangles_distance B z _ hB4 hs.2.1 hs.2.2 hz
  have hnz : ∀ i, z - (scalarNewton^[j]) (lam i) ≠ 0 := by
    intro i hi
    have hpos : 0 < 1 / (2 * B) := by positivity
    have ht := hd i
    rw [hi, norm_zero] at ht
    linarith
  have hinv : ∀ i, ‖(z - (scalarNewton^[j]) (lam i))⁻¹‖ ≤ 2 * B := by
    intro i
    have ht := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
      (show 0 < 1 / (2 * B) by positivity) (hd i)
    simpa only [one_div, inv_inv, norm_inv] using ht
  rw [matrixNewton_iterate_diagonalization V lam R0 a hR ha ha1 hlamNorm hlamRe j,
    similarDiagonal_scalar_sub]
  constructor
  · exact similarDiagonal_isUnit V _ hnz
  · rw [similarDiagonal_inv V _ hnz]
    have ht := spectralNorm_similarDiagonal_le V _ K (2 * B) (by positivity) hV hinv
    nlinarith

end SchurFormal.MatrixNewton
