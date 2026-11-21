module

public import Schur.FrameAlignment
public import Schur.BasisAccumulation
public import Schur.MatrixNewton
public import Schur.FrobeniusMask

/-! An invariant aligned frame makes the discarded rectangular block zero.
The original frame then has the manuscript's 9d/16 discard bound. -/

public section

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.RangeAlignment

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def coordinateProjector {n : ℕ} (keep : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => if keep i then 1 else 0)

@[expose] noncomputable def lowerLeftMask {n : ℕ} (keep : Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) := entryMask (fun i j => !keep i && keep j) A

@[expose] noncomputable def selectedFrameSpace {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (keep : Fin n → Bool) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.span ℂ (Set.range (fun i : {i : Fin n // keep i = true} => qrColumn Z i.val))

theorem coordinateProjector_norm_le_one {n : ℕ} (keep : Fin n → Bool) :
    spectralNorm (coordinateProjector keep) ≤ 1 := by
  apply MatrixNewton.spectralNorm_diagonal_le _ 1 zero_le_one
  intro i
  cases h : keep i <;> simp [h]

theorem coordinateProjector_complement {n : ℕ} (keep : Fin n → Bool) :
    1 - coordinateProjector keep = coordinateProjector (fun i => !keep i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    cases h : keep i <;> simp [coordinateProjector, h]
  · simp [coordinateProjector, Matrix.one_apply, Matrix.diagonal_apply, hij]

theorem lowerLeftMask_eq_compression {n : ℕ} (keep : Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    lowerLeftMask keep A = (1 - coordinateProjector keep) * A * coordinateProjector keep := by
  rw [coordinateProjector_complement]
  ext i j
  simp only [coordinateProjector, Matrix.diagonal_mul, Matrix.mul_diagonal,
    lowerLeftMask, entryMask]
  by_cases hi : keep i = true <;> by_cases hj : keep j = true <;> simp [hi, hj]

theorem lowerLeftMask_norm_le {n : ℕ} (keep : Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) : spectralNorm (lowerLeftMask keep A) ≤ spectralNorm A := by
  rw [lowerLeftMask_eq_compression]
  have hP := coordinateProjector_norm_le_one keep
  have hPc : spectralNorm (1 - coordinateProjector keep) ≤ 1 := by
    rw [coordinateProjector_complement]
    exact coordinateProjector_norm_le_one _
  calc
    _ ≤ spectralNorm ((1 - coordinateProjector keep) * A) * spectralNorm (coordinateProjector keep) := spectralNorm_mul_le _ _
    _ ≤ (spectralNorm (1 - coordinateProjector keep) * spectralNorm A) * spectralNorm (coordinateProjector keep) :=
      mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
    _ ≤ (1 * spectralNorm A) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hPc (spectralNorm_nonneg A)) hP
      (spectralNorm_nonneg _) (by simpa using spectralNorm_nonneg A)
    _ = _ := by ring

theorem qrColumn_inner_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    inner ℂ (qrColumn A i) (qrColumn B j) = (A.conjTranspose * B) i j := by
  simp [qrColumn, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, mul_comm]

theorem unitary_column_inner {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    inner ℂ (qrColumn Z i) (qrColumn Z j) = if i = j then 1 else 0 := by
  rw [qrColumn_inner_eq]
  have hz : Z.conjTranspose * Z = 1 := hZ.1
  rw [hz, Matrix.one_apply]

theorem invariant_frame_lowerLeft_zero {n : ℕ} (C Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (keep : Fin n → Bool)
    (hinv : ∀ x ∈ selectedFrameSpace Z keep,
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C x ∈ selectedFrameSpace Z keep) :
    lowerLeftMask keep (Z.conjTranspose * C * Z) = 0 := by
  ext i j
  by_cases hi : keep i = true
  · simp [lowerLeftMask, entryMask, hi]
  by_cases hj : keep j = true
  · have hjmem : qrColumn Z j ∈ selectedFrameSpace Z keep :=
      Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have hsub : selectedFrameSpace Z keep ≤ (innerSL ℂ (qrColumn Z i)).ker := by
      apply Submodule.span_le.mpr
      rintro x ⟨k, rfl⟩
      change inner ℂ (qrColumn Z i) (qrColumn Z k.val) = 0
      rw [unitary_column_inner Z hZ]
      have hik : i ≠ k.val := by intro h; apply hi; simpa [h] using k.property
      simp [hik]
    have hz := hsub (hinv (qrColumn Z j) hjmem)
    change inner ℂ (qrColumn Z i) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C (qrColumn Z j)) = 0 at hz
    rw [← qrColumn_mul, qrColumn_inner_eq, ← mul_assoc] at hz
    simpa [lowerLeftMask, entryMask, hi, hj] using hz
  · simp [lowerLeftMask, entryMask, hj]

theorem unitary_similarity_difference {n : ℕ} (hn : 0 < n)
    (C Z Z0 : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    spectralNorm (Z.conjTranspose * C * Z - Z0.conjTranspose * C * Z0) ≤
      2 * spectralNorm C * spectralNorm (Z - Z0) := by
  have hZn : spectralNorm Z = 1 := BasisAccumulation.unitary_spectralNorm_eq_one hn Z hZ
  have hZ0n : spectralNorm Z0 = 1 := BasisAccumulation.unitary_spectralNorm_eq_one hn Z0 hZ0
  have heq : Z.conjTranspose * C * Z - Z0.conjTranspose * C * Z0 =
      (Z - Z0).conjTranspose * C * Z + Z0.conjTranspose * C * (Z - Z0) := by
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub]
    abel
  rw [heq]
  calc
    _ ≤ spectralNorm ((Z - Z0).conjTranspose * C * Z) +
        spectralNorm (Z0.conjTranspose * C * (Z - Z0)) := spectralNorm_add_le _ _
    _ ≤ (spectralNorm (Z - Z0).conjTranspose * spectralNorm C) * spectralNorm Z +
        (spectralNorm Z0.conjTranspose * spectralNorm C) * spectralNorm (Z - Z0) := by
      apply add_le_add
      · exact (spectralNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _))
      · exact (spectralNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _))
    _ = _ := by rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose, hZn, hZ0n]; ring

theorem aligned_frame_discard_bound {n : ℕ} (hn : 0 < n)
    (C Z Z0 : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (keep : Fin n → Bool) (hC : spectralNorm C ≤ 3) (d : ℝ) (_hd : 0 ≤ d)
    (hclose : spectralNorm (Z0 - Z) ≤ 3 * d / 32)
    (hinv : ∀ x ∈ selectedFrameSpace Z0 keep,
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C x ∈ selectedFrameSpace Z0 keep) :
    spectralNorm (lowerLeftMask keep (Z.conjTranspose * C * Z)) ≤ 9 * d / 16 := by
  have hzero := invariant_frame_lowerLeft_zero C Z0 hZ0 keep hinv
  have hsub (A B : Matrix (Fin n) (Fin n) ℂ) :
      lowerLeftMask keep (A - B) = lowerLeftMask keep A - lowerLeftMask keep B :=
    entryMask_sub _ A B
  have heq : lowerLeftMask keep (Z.conjTranspose * C * Z) =
      lowerLeftMask keep (Z.conjTranspose * C * Z - Z0.conjTranspose * C * Z0) := by
    rw [hsub, hzero, sub_zero]
  rw [heq]
  have hreverse : spectralNorm (Z - Z0) ≤ 3 * d / 32 := by
    simpa only [spectralNorm_eq_l2_opNorm, norm_sub_rev] using hclose
  calc
    _ ≤ spectralNorm (Z.conjTranspose * C * Z - Z0.conjTranspose * C * Z0) := lowerLeftMask_norm_le _ _
    _ ≤ 2 * spectralNorm C * spectralNorm (Z - Z0) := unitary_similarity_difference hn C Z Z0 hZ hZ0
    _ ≤ 2 * 3 * (3 * d / 32) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num)) hreverse
        (spectralNorm_nonneg _) (by norm_num)
    _ = 9 * d / 16 := by ring

/-- The one-sided extraction estimate alone supplies the full-frame alignment
and the actual discarded-block bound. -/
theorem range_angle_discard_bound {n : ℕ} (hn : 0 < n)
    (C Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (keep : Fin n → Bool) (U : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hdim : Module.finrank ℂ U = Module.finrank ℂ (selectedFrameSpace Z keep))
    (hC : spectralNorm C ≤ 3) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hgap : ∀ x ∈ selectedFrameSpace Z keep, ‖Uᗮ.starProjection x‖ ≤ (d / 32) * ‖x‖)
    (hinv : ∀ x ∈ U, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C x ∈ U) :
    ∃ Z0 : Matrix (Fin n) (Fin n) ℂ,
      Z0 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ spectralNorm (Z0 - Z) ≤ 3 * d / 32 ∧
      selectedFrameSpace Z0 keep = U ∧
      lowerLeftMask keep (Z0.conjTranspose * C * Z0) = 0 ∧
      spectralNorm (lowerLeftMask keep (Z.conjTranspose * C * Z)) ≤ 9 * d / 16 := by
  obtain ⟨Z0, hZ0, hclose, hspan⟩ := exists_aligned_full_frame U (selectedFrameSpace Z keep) hdim
    Z hZ (fun i : {i : Fin n // keep i = true} => i.val) rfl (d / 32)
    (by positivity) (by linarith) hgap
  have hspace : selectedFrameSpace Z0 keep = U := hspan
  have hclose' : spectralNorm (Z0 - Z) ≤ 3 * d / 32 := by
    convert hclose using 1 <;> ring
  have hinv' : ∀ x ∈ selectedFrameSpace Z0 keep,
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C x ∈ selectedFrameSpace Z0 keep := by
    intro x hx
    rw [hspace] at hx ⊢
    exact hinv x hx
  exact ⟨Z0, hZ0, hclose', hspace, invariant_frame_lowerLeft_zero C Z0 hZ0 keep hinv',
    aligned_frame_discard_bound hn C Z Z0 hZ hZ0 keep hC d hd hclose' hinv'⟩

end SchurFormal.RangeAlignment
