module

public import Schur.GaussianIsotropy

/-! The isotropic complex-vector law has independent standard complex coordinates.
This identifies the coordinate convention used by the finite Gaussian sampler. -/

public section

open MeasureTheory ProbabilityTheory

namespace SchurFormal.Gaussian

theorem stdGaussian_complex_pi {n : ℕ} :
    (Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin n)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℂ (Fin n))
  ext t
  simp_rw [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow,
    EuclideanSpace.norm_sq_eq]
  simp [Finset.sum_div, neg_div]

theorem complexGaussian_two_pi {n : ℕ} :
    (Measure.pi (fun _ : Fin n => complexGaussian 0 2)).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin n)) := by
  simpa only [complexGaussian_two_eq_stdGaussian] using stdGaussian_complex_pi (n := n)

#print axioms stdGaussian_complex_pi
#print axioms complexGaussian_two_pi

end SchurFormal.Gaussian
