module

public import Schur.GaussianArea
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Nonzero polynomials vanish with probability zero under independent
atomless complex coordinates. No spectral separation estimate is used. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] def scalarConsEquiv (n : ℕ) :
    (ℂ × (Fin n → ℂ)) ≃ᵐ (Fin (n + 1) → ℂ) where
  toFun := fun p => Fin.cons p.1 p.2
  invFun := fun x => (x 0, fun i => x i.succ)
  left_inv := by intro p; cases p; rfl
  right_inv := by
    intro x
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    exact Fin.cases measurable_fst
      (fun j => (measurable_pi_apply j).comp measurable_snd) i
  measurable_invFun := by
    change Measurable (fun x : Fin (n + 1) → ℂ => (x 0, fun i : Fin n => x i.succ))
    fun_prop

theorem scalarPi_cons_map (n : ℕ) (mu : Measure ℂ) [IsProbabilityMeasure mu] :
    (mu.prod (Measure.pi (fun _ : Fin n => mu))).map (scalarConsEquiv n) =
      Measure.pi (fun _ : Fin (n + 1) => mu) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have hpre : scalarConsEquiv n ⁻¹' Set.univ.pi s =
      s 0 ×ˢ Set.univ.pi (fun i : Fin n => s i.succ) := by
    ext p
    simp [scalarConsEquiv, Set.mem_pi, Fin.forall_fin_succ]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

theorem polynomial_zero_set_null (p : Polynomial ℂ) (hp : p ≠ 0)
    (mu : Measure ℂ) [NullSingletonClass mu] : mu {z | p.eval z = 0} = 0 := by
  exact (Polynomial.finite_setOfPred_isRoot hp).measure_zero mu

theorem eval_finCons {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (x : Fin n → ℂ) (y : ℂ) :
    MvPolynomial.eval (Fin.cons y x) p =
      Polynomial.eval y (Polynomial.map (MvPolynomial.eval x)
        ((MvPolynomial.finSuccEquiv ℂ n) p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hp, MvPolynomial.finSuccEquiv_X_zero]
    · simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem measurable_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Measurable (fun x : Fin n → ℂ => MvPolynomial.eval x p) := by
  exact p.continuous_eval.measurable

theorem mvPolynomial_zero_set_null (mu : Measure ℂ) [IsProbabilityMeasure mu]
    [NullSingletonClass mu] {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) :
    (Measure.pi (fun _ : Fin n => mu)) {x | MvPolynomial.eval x p = 0} = 0 := by
  classical
  induction n with
  | zero =>
    have hconst : p = MvPolynomial.C (p.coeff 0) := by
      ext m
      have hm : m = 0 := Subsingleton.elim _ _
      subst m
      simp
    have hc : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp
      rw [hconst, hc, map_zero]
    have hnone : {x : Fin 0 → ℂ | MvPolynomial.eval x p = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hc
      change MvPolynomial.eval x p = 0 at hx
      rw [hconst, MvPolynomial.eval_C] at hx
      exact hx
    rw [hnone, measure_empty]
  | succ n ih =>
    let q := (MvPolynomial.finSuccEquiv ℂ n) p
    have hq : q ≠ 0 := by
      intro hzero
      apply hp
      exact (MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [q] using hzero)
    obtain ⟨k, hk⟩ : ∃ k, q.coeff k ≠ 0 := by
      by_contra h
      apply hq
      apply Polynomial.ext
      intro k
      exact not_not.mp (not_exists.mp h k)
    have hcoeff := ih (q.coeff k) hk
    have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => mu),
        MvPolynomial.eval x (q.coeff k) ≠ 0 := by
      exact measure_eq_zero_iff_ae_notMem.mp hcoeff
    let S : Set (Fin (n + 1) → ℂ) := {x | MvPolynomial.eval x p = 0}
    have hS : MeasurableSet S := by
      exact (measurableSet_singleton (0 : ℂ)).preimage (measurable_mvPolynomial_eval p)
    rw [← scalarPi_cons_map n mu, Measure.map_apply (scalarConsEquiv n).measurable hS,
      Measure.prod_apply_symm (hS.preimage (scalarConsEquiv n).measurable)]
    calc
      _ = ∫⁻ _x : Fin n → ℂ, (0 : ℝ≥0∞) ∂Measure.pi (fun _ : Fin n => mu) := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        have hmap : Polynomial.map (MvPolynomial.eval x) q ≠ 0 := by
          intro hzero
          have hkzero := congrArg (fun f : Polynomial ℂ => f.coeff k) hzero
          apply hx
          simpa using hkzero
        have hfibre : (fun y => (y, x)) ⁻¹' (scalarConsEquiv n ⁻¹' S) =
            {y | Polynomial.eval y (Polynomial.map (MvPolynomial.eval x) q) = 0} := by
          ext y
          change (MvPolynomial.eval (Fin.cons y x) p = 0) ↔
            (Polynomial.eval y (Polynomial.map (MvPolynomial.eval x) q) = 0)
          exact Iff.of_eq (congrArg (fun z : ℂ => z = 0) (eval_finCons p x y))
        rw [hfibre]
        exact polynomial_zero_set_null _ hmap mu
      _ = 0 := by simp

/-- The null-set conclusion for the actual nondegenerate complex Gaussian law. -/
theorem complexGaussian_mvPolynomial_zero_set_null (mean : ℂ) (v : ℝ≥0)
    (hv : v ≠ 0) {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) :
    (Measure.pi (fun _ : Fin n => complexGaussian mean v))
      {x | MvPolynomial.eval x p = 0} = 0 := by
  let : NullSingletonClass (complexGaussian mean v) :=
    ⟨fun z => complexGaussian_singleton mean z v hv⟩
  exact mvPolynomial_zero_set_null _ p hp

#print axioms scalarPi_cons_map
#print axioms polynomial_zero_set_null
#print axioms eval_finCons
#print axioms measurable_mvPolynomial_eval
#print axioms mvPolynomial_zero_set_null
#print axioms complexGaussian_mvPolynomial_zero_set_null

end SchurFormal.Gaussian
