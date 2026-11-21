module

public import Schur.GaussianResolventPoles

/-! Explicit finite separation and bounded remainders for simple poles. -/

public section

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem exists_finite_separation_radius {ι : Type*} [Fintype ι]
    (lam : ι → ℂ) (hinj : Function.Injective lam) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ i j, i ≠ j → 2 * rho ≤ ‖lam i - lam j‖ := by
  classical
  let D : ℝ := 1 + ∑ i, ∑ j, ‖lam i - lam j‖⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / (2 * D), by positivity, ?_⟩
  intro i j hij
  have hgap : 0 < ‖lam i - lam j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hinj h)))
  have hr : ‖lam i - lam j‖⁻¹ ≤ ∑ k, ‖lam i - lam k‖⁻¹ :=
    Finset.single_le_sum (f := fun k : ι => ‖lam i - lam k‖⁻¹)
      (fun k _ => by positivity) (Finset.mem_univ j)
  have ht : (∑ k, ‖lam i - lam k‖⁻¹) ≤ ∑ l, ∑ k, ‖lam l - lam k‖⁻¹ :=
    Finset.single_le_sum (f := fun l : ι => ∑ k, ‖lam l - lam k‖⁻¹)
      (fun l _ => by positivity) (Finset.mem_univ i)
  have hi : ‖lam i - lam j‖⁻¹ ≤ D := by dsimp [D]; linarith
  have hm : 1 ≤ D * ‖lam i - lam j‖ := by
    have h := mul_le_mul_of_nonneg_right hi (norm_nonneg (lam i - lam j))
    rw [inv_mul_cancel₀ hgap.ne'] at h
    exact h
  have heq : 2 * (1 / (2 * D)) = 1 / D := by field_simp
  rw [heq]
  exact (div_le_iff₀ hD).mpr (by nlinarith)

theorem exists_uniform_finitePole_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ι → ℂ) (residue : ι → E) (rho : ℝ) (hrho : 0 < rho)
    (hsep : ∀ i j, i ≠ j → 2 * rho ≤ ‖lam i - lam j‖) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i z, ‖z - lam i‖ < rho →
      ‖∑ k ∈ Finset.univ.erase i, (z - lam k)⁻¹ • residue k‖ ≤ b := by
  let rowBound : ι → ℝ := fun i =>
    ∑ k ∈ Finset.univ.erase i, 2 * ‖residue k‖ / ‖lam i - lam k‖
  let b : ℝ := ∑ i, rowBound i
  have hrow (i : ι) : 0 ≤ rowBound i := by dsimp [rowBound]; positivity
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => hrow i)
  refine ⟨b, hb, ?_⟩
  intro i z hz
  have hlocal := finitePole_remainder_bound lam residue i rho hrho
    (fun k hki => hsep i k (Ne.symm hki)) z hz
  have hle : rowBound i ≤ b := Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ i)
  exact hlocal.trans hle

#print axioms exists_finite_separation_radius
#print axioms exists_uniform_finitePole_remainder

end SchurFormal.Gaussian
