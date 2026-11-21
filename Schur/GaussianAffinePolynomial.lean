module

public import Schur.GaussianPolynomial

/-! Invertible affine coordinate substitutions preserve the null-set theorem. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def affineSubstitution {ι : Type*} (a : ι → ℂ) (sigma : ℂ) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
    MvPolynomial.C sigma * MvPolynomial.X i)

theorem affineSubstitution_inverse_comp {ι : Type*} (a : ι → ℂ)
    (sigma : ℂ) (hsigma : sigma ≠ 0) :
    (affineSubstitution (fun i => -a i / sigma) sigma⁻¹).comp
      (affineSubstitution a sigma) = AlgHom.id ℂ (MvPolynomial ι ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, affineSubstitution, MvPolynomial.aeval_X,
    map_add, map_mul, MvPolynomial.aeval_C, AlgHom.id_apply]
  change MvPolynomial.C (a i) + MvPolynomial.C sigma *
    (MvPolynomial.C (-a i / sigma) + MvPolynomial.C sigma⁻¹ * MvPolynomial.X i) =
      MvPolynomial.X i
  have hc : MvPolynomial.C sigma * MvPolynomial.C sigma⁻¹ =
      (1 : MvPolynomial ι ℂ) := by
    rw [← map_mul, mul_inv_cancel₀ hsigma, map_one]
  have ha : MvPolynomial.C (a i) + MvPolynomial.C sigma *
      MvPolynomial.C (-a i / sigma) = (0 : MvPolynomial ι ℂ) := by
    rw [← map_mul, ← map_add]
    have heq : a i + sigma * (-a i / sigma) = 0 := by field_simp; ring
    rw [heq, map_zero]
  calc
    _ = (MvPolynomial.C (a i) + MvPolynomial.C sigma * MvPolynomial.C (-a i / sigma)) +
        (MvPolynomial.C sigma * MvPolynomial.C sigma⁻¹) * MvPolynomial.X i := by ring
    _ = MvPolynomial.X i := by rw [ha, hc]; simp

theorem affineSubstitution_injective {ι : Type*} (a : ι → ℂ)
    (sigma : ℂ) (hsigma : sigma ≠ 0) : Function.Injective (affineSubstitution a sigma) := by
  have hleft : Function.LeftInverse (affineSubstitution (fun i => -a i / sigma) sigma⁻¹)
      (affineSubstitution a sigma) := by
    intro p
    exact congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => f p)
      (affineSubstitution_inverse_comp a sigma hsigma)
  exact hleft.injective

theorem eval_affineSubstitution {ι : Type*} (a x : ι → ℂ) (sigma : ℂ)
    (p : MvPolynomial ι ℂ) :
    MvPolynomial.eval x (affineSubstitution a sigma p) =
      MvPolynomial.eval (fun i => a i + sigma * x i) p := by
  have hh : (MvPolynomial.eval x).comp (affineSubstitution a sigma).toRingHom =
      MvPolynomial.eval (fun i => a i + sigma * x i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affineSubstitution]
    · intro i
      simp [affineSubstitution]
  exact congrArg (fun f : MvPolynomial ι ℂ →+* ℂ => f p) hh

theorem affine_mvPolynomial_zero_set_null (mu : Measure ℂ) [IsProbabilityMeasure mu]
    [NullSingletonClass mu] {n : ℕ} (a : Fin n → ℂ) (sigma : ℂ) (hsigma : sigma ≠ 0)
    (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) :
    (Measure.pi (fun _ : Fin n => mu))
      {x | MvPolynomial.eval (fun i => a i + sigma * x i) p = 0} = 0 := by
  have hnonzero : affineSubstitution a sigma p ≠ 0 := by
    intro hzero
    apply hp
    apply affineSubstitution_injective a sigma hsigma
    simpa using hzero
  have heq : {x : Fin n → ℂ | MvPolynomial.eval (fun i => a i + sigma * x i) p = 0} =
      {x | MvPolynomial.eval x (affineSubstitution a sigma p) = 0} := by
    ext x
    change (MvPolynomial.eval (fun i => a i + sigma * x i) p = 0) ↔
      (MvPolynomial.eval x (affineSubstitution a sigma p) = 0)
    rw [eval_affineSubstitution]
  rw [heq]
  exact mvPolynomial_zero_set_null mu _ hnonzero

#print axioms affineSubstitution_inverse_comp
#print axioms affineSubstitution_injective
#print axioms eval_affineSubstitution
#print axioms affine_mvPolynomial_zero_set_null

end SchurFormal.Gaussian
