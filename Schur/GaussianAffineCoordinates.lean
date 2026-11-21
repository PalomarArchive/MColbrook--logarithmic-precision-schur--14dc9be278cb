module

public import Schur.GaussianPairCoordinates
public import Schur.GaussianScaling

/-! Exact affine pushforwards for projected two-by-two Gaussian coordinates. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

theorem complexGaussian_map_add_const (mu c : ℂ) (v : ℝ≥0) :
    (complexGaussian mu v).map (fun z => z + c) = complexGaussian (mu + c) v := by
  unfold complexGaussian
  rw [Measure.map_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  simp only [Complex.add_re, Complex.add_im]
  rw [← gaussianReal_map_add_const c.re, ← gaussianReal_map_add_const c.im,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map Complex.measurableEquivRealProd.symm.measurable (by fun_prop)]
  congr 1

theorem complexGaussian_affine_one (mu : ℂ) (sigma : ℝ) :
    (complexGaussian 0 1).map (fun z => mu + (sigma : ℂ) * z) =
      complexGaussian mu (NNReal.mk (sigma ^ 2) (sq_nonneg sigma)) := by
  calc
    _ = ((complexGaussian 0 1).map (fun z => (sigma : ℂ) * z)).map
        (fun z => z + mu) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext z
      exact add_comm _ _
    _ = _ := by
      rw [complexGaussian_map_real_mul, complexGaussian_map_add_const]
      simp

theorem pairGaussian_affine_one (b : GaussianPairSpace) (sigma : ℝ) :
    (pairGaussian (0, 0) 1).map (fun x => b + (sigma : ℂ) • x) =
      pairGaussian (b.ofLp.1, b.ofLp.2) (NNReal.mk (sigma ^ 2) (sq_nonneg sigma)) := by
  unfold pairGaussian
  rw [Measure.map_map (by fun_prop)
    (WithLp.volume_preserving_toLp ℂ ℂ).measurable]
  rw [← complexGaussian_affine_one b.ofLp.1 sigma,
    ← complexGaussian_affine_one b.ofLp.2 sigma,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (WithLp.volume_preserving_toLp ℂ ℂ).measurable (by fun_prop)]
  congr 1

@[expose] noncomputable def fourMeanCoordinates (b : GaussianFourSpace) :
    (ℂ × ℂ) × (ℂ × ℂ) :=
  ((b.ofLp.1.ofLp.1, b.ofLp.1.ofLp.2), (b.ofLp.2.ofLp.1, b.ofLp.2.ofLp.2))

theorem fourGaussian_affine_one (b : GaussianFourSpace) (sigma : ℝ) :
    (fourGaussian ((0, 0), (0, 0)) 1).map (fun x => b + (sigma : ℂ) • x) =
      fourGaussian (fourMeanCoordinates b) (NNReal.mk (sigma ^ 2) (sq_nonneg sigma)) := by
  unfold fourGaussian fourMeanCoordinates
  rw [Measure.map_map (by fun_prop)
    (WithLp.volume_preserving_toLp GaussianPairSpace GaussianPairSpace).measurable]
  rw [← pairGaussian_affine_one b.ofLp.1 sigma,
    ← pairGaussian_affine_one b.ofLp.2 sigma,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map
      (WithLp.volume_preserving_toLp GaussianPairSpace GaussianPairSpace).measurable
      (by fun_prop)]
  congr 1

theorem properGaussian_affine_two_columns_pack_law
    (b : GaussianFourSpace) (sigma : ℝ) :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian 2)).map
      (fun cols => b + (sigma : ℂ) • packTwoColumns cols) =
        fourGaussian (fourMeanCoordinates b) (NNReal.mk (sigma ^ 2) (sq_nonneg sigma)) := by
  have hp : Measurable packTwoColumns := by unfold packTwoColumns; fun_prop
  calc
    _ = ((Measure.pi (fun _ : Fin 2 => properVectorGaussian 2)).map packTwoColumns).map
        (fun x => b + (sigma : ℂ) • x) := by
      rw [Measure.map_map (by fun_prop) hp]
      rfl
    _ = _ := by rw [properGaussian_two_columns_pack_law, fourGaussian_affine_one]

#print axioms complexGaussian_map_add_const
#print axioms complexGaussian_affine_one
#print axioms pairGaussian_affine_one
#print axioms fourGaussian_affine_one
#print axioms properGaussian_affine_two_columns_pack_law
end SchurFormal.Gaussian
