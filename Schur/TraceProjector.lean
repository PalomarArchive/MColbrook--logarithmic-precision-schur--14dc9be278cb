module

public import Schur.ComputedProjector
public import Mathlib.LinearAlgebra.Trace

/-! The exact trace of the idempotent is its actual range dimension.
This fixes the integer whose value the rounded trace must recover. -/

public section

namespace SchurFormal.ComputedProjector

set_option backward.isDefEq.respectTransparency false

theorem trace_toEuclideanCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A).toLinearMap = A.trace := by
  let e : (Fin m → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm
  have heq : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A).toLinearMap = e.conj A.toLin' := by
    ext x i
    rfl
  rw [heq, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem idempotent_matrix_trace_rank {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (hP : P * P = P) :
    P.trace = (Module.finrank ℂ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) P).range : ℂ) := by
  let f := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) P).toLinearMap
  have hf : IsIdempotentElem f := by
    have ht := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ =>
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A) hP
    rw [map_mul] at ht
    exact congrArg ContinuousLinearMap.toLinearMap ht
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  dsimp [f] at ht
  rw [trace_toEuclideanCLM] at ht
  exact ht

@[expose] noncomputable def projectorRangeRank {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) : ℕ :=
  Module.finrank ℂ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (negativeProjector V lam)).range

theorem negativeProjector_trace_rank {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :
    (negativeProjector V lam).trace.re = (projectorRangeRank V lam : ℝ) := by
  have ht := idempotent_matrix_trace_rank (negativeProjector V lam) (negativeProjector_idempotent V lam)
  simpa only [projectorRangeRank, Complex.natCast_re] using congrArg Complex.re ht

theorem projectorRangeRank_le {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) : projectorRangeRank V lam ≤ m := by
  have ht := Submodule.finrank_le
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (negativeProjector V lam)).range
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by
    rw [(WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).finrank_eq]
    simp
  rw [hdim] at ht
  exact ht

end SchurFormal.ComputedProjector
