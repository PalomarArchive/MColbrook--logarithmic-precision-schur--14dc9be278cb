module

public import Schur.QRBackward
public import Mathlib.Tactic

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

open WithLp
open scoped Matrix

/-- The same Euclidean unit-ball definition as spectralNorm, with two dimensions. -/
@[expose] noncomputable def qrRectangularNorm {m r : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ x : Fin r → ℂ, euclideanNorm x ≤ 1 ∧ v = euclideanNorm (Y *ᵥ x)}

@[expose] def qrTakePrefix (r s : ℕ) (x : Fin (r + s) → ℂ) : Fin r → ℂ :=
  fun j => x (Fin.castAdd s j)

@[expose] def qrExtendPrefix (s : ℕ) {r : ℕ} (x : Fin r → ℂ) : Fin (r + s) → ℂ :=
  Fin.append x (fun _ => 0)

@[expose] def qrPadRight (s : ℕ) {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin m) (Fin (r + s)) ℂ := fun i => Fin.append (Y i) (fun _ => 0)

@[expose] def qrFirstColumns (r s : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin (r + s)) ℂ) : Matrix (Fin m) (Fin r) ℂ :=
  fun i j => A i (Fin.castAdd s j)

theorem qrTake_extend (r s : ℕ) (x : Fin r → ℂ) :
    qrTakePrefix r s (qrExtendPrefix s x) = x := by
  funext j
  simp [qrTakePrefix, qrExtendPrefix]

theorem qrExtendPrefix_norm (r s : ℕ) (x : Fin r → ℂ) :
    euclideanNorm (qrExtendPrefix s x) = euclideanNorm x := by
  rw [euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp]
  have hs : ‖(toLp 2 (qrExtendPrefix s x) : EuclideanSpace ℂ (Fin (r + s)))‖ ^ 2 =
      ‖(toLp 2 x : EuclideanSpace ℂ (Fin r))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    simp [qrExtendPrefix]
  nlinarith [norm_nonneg (toLp 2 (qrExtendPrefix s x) : EuclideanSpace ℂ (Fin (r + s))),
    norm_nonneg (toLp 2 x : EuclideanSpace ℂ (Fin r))]

theorem qrTakePrefix_norm_le (r s : ℕ) (x : Fin (r + s) → ℂ) :
    euclideanNorm (qrTakePrefix r s x) ≤ euclideanNorm x := by
  rw [euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp]
  have hs : ‖(toLp 2 (qrTakePrefix r s x) : EuclideanSpace ℂ (Fin r))‖ ^ 2 ≤
      ‖(toLp 2 x : EuclideanSpace ℂ (Fin (r + s)))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    change (∑ i : Fin r, ‖x (Fin.castAdd s i)‖ ^ 2) ≤
      (∑ i : Fin r, ‖x (Fin.castAdd s i)‖ ^ 2) + ∑ j : Fin s, ‖x (Fin.natAdd r j)‖ ^ 2
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith [norm_nonneg (toLp 2 (qrTakePrefix r s x) : EuclideanSpace ℂ (Fin r)),
    norm_nonneg (toLp 2 x : EuclideanSpace ℂ (Fin (r + s)))]

theorem qrPadRight_mulVec (r s m : ℕ) (Y : Matrix (Fin m) (Fin r) ℂ)
    (x : Fin (r + s) → ℂ) :
    qrPadRight s Y *ᵥ x = Y *ᵥ qrTakePrefix r s x := by
  ext i
  simp [qrPadRight, qrTakePrefix, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem qrFirstColumns_pad (r s m : ℕ) (Y : Matrix (Fin m) (Fin r) ℂ) :
    qrFirstColumns r s (qrPadRight s Y) = Y := by
  ext i j
  simp [qrFirstColumns, qrPadRight]

theorem qrFirstColumns_add (r s m : ℕ) (A B : Matrix (Fin m) (Fin (r + s)) ℂ) :
    qrFirstColumns r s (A + B) = qrFirstColumns r s A + qrFirstColumns r s B := rfl

theorem qrFirstColumns_sub (r s m : ℕ) (A B : Matrix (Fin m) (Fin (r + s)) ℂ) :
    qrFirstColumns r s (A - B) = qrFirstColumns r s A - qrFirstColumns r s B := rfl

theorem qrFirstColumns_mul (r s m : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin (r + s)) ℂ) :
    qrFirstColumns r s (Z * A) = Z * qrFirstColumns r s A := rfl

theorem qrFirstColumns_mulVec (r s : ℕ) (A : Matrix (Fin (r + s)) (Fin (r + s)) ℂ)
    (x : Fin r → ℂ) :
    qrFirstColumns r s A *ᵥ x = A *ᵥ qrExtendPrefix s x := by
  ext i
  simp [qrFirstColumns, qrExtendPrefix, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem qrPadRight_norm (r s : ℕ) (Y : Matrix (Fin (r + s)) (Fin r) ℂ) :
    spectralNorm (qrPadRight s Y) = qrRectangularNorm Y := by
  rw [spectralNorm, qrRectangularNorm]
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨qrTakePrefix r s x, (qrTakePrefix_norm_le r s x).trans hx, ?_⟩
    change euclideanNorm (qrPadRight s Y *ᵥ x) = euclideanNorm (Y *ᵥ qrTakePrefix r s x)
    exact congrArg euclideanNorm (qrPadRight_mulVec r s (r + s) Y x)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨qrExtendPrefix s x, ?_, ?_⟩
    · simpa only [qrExtendPrefix_norm] using hx
    · have h := qrPadRight_mulVec r s (r + s) Y (qrExtendPrefix s x)
      rw [qrTake_extend] at h
      change euclideanNorm (Y *ᵥ x) = euclideanNorm (qrPadRight s Y *ᵥ qrExtendPrefix s x)
      exact (congrArg euclideanNorm h).symm

theorem qrFirstColumns_norm_le (r s : ℕ) (A : Matrix (Fin (r + s)) (Fin (r + s)) ℂ) :
    qrRectangularNorm (qrFirstColumns r s A) ≤ spectralNorm A := by
  unfold qrRectangularNorm
  apply csSup_le
  · refine ⟨0, 0, ?_, ?_⟩ <;> simp [euclideanNorm]
  · rintro v ⟨x, hx, rfl⟩
    rw [qrFirstColumns_mulVec]
    have h := (Matrix.toEuclideanCLM (n := Fin (r + s)) (𝕜 := ℂ) A).le_opNorm
      (toLp 2 (qrExtendPrefix s x))
    have he : euclideanNorm (A *ᵥ qrExtendPrefix s x) ≤
        spectralNorm A * euclideanNorm (qrExtendPrefix s x) := by
      simpa only [Matrix.toEuclideanCLM_toLp, ← euclideanNorm_eq_norm_toLp,
        ← spectralNorm_eq_opNorm] using h
    have hx' : euclideanNorm (qrExtendPrefix s x) ≤ 1 := by
      simpa only [qrExtendPrefix_norm] using hx
    simpa only [mul_one] using he.trans
      (mul_le_mul_of_nonneg_left hx' (spectralNorm_nonneg A))

end SchurFormal
