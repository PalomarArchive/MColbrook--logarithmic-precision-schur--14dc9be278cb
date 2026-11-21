module
public import Schur.FrameDiscard
public import Schur.RangeProjector
public import Schur.SpectralProjectorPolynomials
public section
open WithLp
open scoped Matrix
namespace SchurFormal.RangeAlignment
set_option backward.isDefEq.respectTransparency false

theorem frame_projector_selected_column {n : ℕ}
    (P Z : Matrix (Fin n) (Fin n) ℂ) (hP : P*P=P)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (keep : Fin n → Bool)
    (hspace : selectedFrameSpace Z keep =
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P).range)
    (i j : Fin n) (hj : keep j = true) :
    (Z.conjTranspose*P*Z) i j = if i=j then 1 else 0 := by
  have hPP : (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P).comp
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P) =
      Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P := by
    apply ContinuousLinearMap.ext
    intro x
    change Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P x) =
      Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P x
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) A x) hP
    simpa only [map_mul,mul_apply_eq_comp] using h
  have hx : qrColumn Z j ∈ (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P).range := by
    rw [← hspace]
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  have hfix := projector_apply_eq_self_on_range
    (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P) hPP (qrColumn Z j) hx
  calc
    _ = inner ℂ (qrColumn Z i)
        (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P (qrColumn Z j)) := by
      rw [← qrColumn_mul,qrColumn_inner_eq,mul_assoc]
    _ = inner ℂ (qrColumn Z i) (qrColumn Z j) := by rw [hfix]
    _ = _ := unitary_column_inner Z hZ i j

theorem frame_projector_unselected_row {n : ℕ}
    (P Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (keep : Fin n → Bool)
    (hspace : selectedFrameSpace Z keep =
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P).range)
    (i j : Fin n) (hi : keep i ≠ true) : (Z.conjTranspose*P*Z) i j = 0 := by
  have hsub : selectedFrameSpace Z keep ≤ (innerSL ℂ (qrColumn Z i)).ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨k,rfl⟩
    change inner ℂ (qrColumn Z i) (qrColumn Z k.val) = 0
    rw [unitary_column_inner Z hZ]
    have hik : i ≠ k.val := by intro h; apply hi; simpa [h] using k.property
    simp [hik]
  have hx : Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P (qrColumn Z j) ∈
      selectedFrameSpace Z keep := by
    rw [hspace]
    exact ⟨qrColumn Z j,rfl⟩
  have h := hsub hx
  change inner ℂ (qrColumn Z i)
    (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P (qrColumn Z j)) = 0 at h
  rw [← qrColumn_mul,qrColumn_inner_eq,← mul_assoc] at h
  exact h

theorem frame_projector_selected_block {n m : ℕ}
    (P Z : Matrix (Fin n) (Fin n) ℂ) (hP : P*P=P)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (keep : Fin n → Bool)
    (hspace : selectedFrameSpace Z keep =
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P).range)
    (idx : Fin m ↪ Fin n) (hidx : ∀ i, keep (idx i)=true) :
    (Z.conjTranspose*P*Z).submatrix idx idx = 1 := by
  ext i j
  have h := frame_projector_selected_column P Z hP hZ keep hspace (idx i) (idx j) (hidx j)
  simpa only [Matrix.submatrix_apply,Matrix.one_apply,idx.injective.eq_iff] using h

theorem frame_projector_unselected_block {n m : ℕ}
    (P Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (keep : Fin n → Bool)
    (hspace : selectedFrameSpace Z keep =
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) P).range)
    (idx : Fin m ↪ Fin n) (hidx : ∀ i, keep (idx i)≠true) :
    (Z.conjTranspose*P*Z).submatrix idx idx = 0 := by
  ext i j
  exact frame_projector_unselected_row P Z hZ keep hspace (idx i) (idx j) (hidx i)
end SchurFormal.RangeAlignment
