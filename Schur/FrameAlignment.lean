module

public import Schur.RangeAlignment
public import Schur.QRMatrixColumns

/-! The exact unitary alignment acts on the whole completed QR frame. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.RangeAlignment

set_option backward.isDefEq.respectTransparency false

theorem qrColumn_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    qrColumn (A * B) j = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A (qrColumn B j) := by
  simp only [qrColumn, Matrix.toEuclideanCLM_toLp]
  rfl

theorem aligned_frame_span {n : ℕ} {ι : Type*}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (Z R : Matrix (Fin n) (Fin n) ℂ) (idx : ι → Fin n)
    (hV : V = Submodule.span ℂ (Set.range (fun i => qrColumn Z (idx i))))
    (hinto : ∀ x ∈ V, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R x ∈ U)
    (honto : ∀ y ∈ U, ∃ x ∈ V, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R x = y) :
    Submodule.span ℂ (Set.range (fun i => qrColumn (R * Z) (idx i))) = U := by
  let f := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R).toLinearMap
  have hmap : V.map f = U := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hinto v hv
    · intro hx
      obtain ⟨v, hv, hRv⟩ := honto x hx
      exact ⟨v, hv, hRv⟩
  have himage : f '' Set.range (fun i => qrColumn Z (idx i)) =
      Set.range (fun i => qrColumn (R * Z) (idx i)) := by
    ext x
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, qrColumn_mul R Z (idx i)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨qrColumn Z (idx i), ⟨i, rfl⟩, (qrColumn_mul R Z (idx i)).symm⟩
  rw [hV, Submodule.map_span, himage] at hmap
  exact hmap

/-- Any selected columns of the full unitary frame are aligned without
altering the dimension-free distance bound. -/
theorem exists_aligned_full_frame {n : ℕ} {ι : Type*}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hdim : Module.finrank ℂ U = Module.finrank ℂ V)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (idx : ι → Fin n)
    (hV : V = Submodule.span ℂ (Set.range (fun i => qrColumn Z (idx i))))
    (theta : ℝ) (htheta0 : 0 ≤ theta) (htheta : theta ≤ 1 / 32)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) :
    ∃ Z0 : Matrix (Fin n) (Fin n) ℂ,
      Z0 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ spectralNorm (Z0 - Z) ≤ 3 * theta ∧
      Submodule.span ℂ (Set.range (fun i => qrColumn Z0 (idx i))) = U := by
  obtain ⟨R, hR, hRn, hinto, honto⟩ := exists_unitary_range_alignment U V hdim theta htheta0 htheta hgap
  refine ⟨R * Z, mul_mem hR hZ, ?_, aligned_frame_span U V Z R idx hV hinto honto⟩
  have heq : R * Z - Z = (R - 1) * Z := by rw [sub_mul, one_mul]
  rw [heq, spectralNorm_mul_unitary (R - 1) Z hZ, spectralNorm_eq_l2_opNorm]
  exact hRn

end SchurFormal.RangeAlignment
