module
public import Schur.GaussianProperVectors
public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def firstTwoRowsEquiv (m n : ℕ) :
    (Fin (2+m) → EuclideanSpace ℂ (Fin n)) ≃ᵐ
      (Fin 2 → EuclideanSpace ℂ (Fin n)) ×
      (Fin m → EuclideanSpace ℂ (Fin n)) where
  toFun := fun rows => (fun j => rows (j.castAdd m), fun k => rows (k.natAdd 2))
  invFun := fun pair i => Fin.addCases (motive := fun _ : Fin (2+m) => EuclideanSpace ℂ (Fin n)) pair.1 pair.2 i
  left_inv := by
    intro rows
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp
  right_inv := by
    intro pair
    apply Prod.ext <;> funext i <;> simp
  measurable_toFun := by
    change Measurable (fun rows : Fin (2+m) → EuclideanSpace ℂ (Fin n) =>
      (fun j : Fin 2 => rows (j.castAdd m), fun k : Fin m => rows (k.natAdd 2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun pair :
      (Fin 2 → EuclideanSpace ℂ (Fin n)) × (Fin m → EuclideanSpace ℂ (Fin n)) =>
        fun i : Fin (2+m) => Fin.addCases (motive := fun _ : Fin (2+m) => EuclideanSpace ℂ (Fin n)) pair.1 pair.2 i)
    apply Measurable.of_eval
    intro i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp <;> fun_prop

theorem properRows_firstTwo_inverse_law (m n : ℕ) :
    ((Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).prod
      (Measure.pi (fun _ : Fin m => properVectorGaussian n))).map
        (firstTwoRowsEquiv m n).symm =
      Measure.pi (fun _ : Fin (2+m) => properVectorGaussian n) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have hpre : (firstTwoRowsEquiv m n).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin 2 => s (j.castAdd m)) ×ˢ
      Set.univ.pi (fun k : Fin m => s (k.natAdd 2)) := by
    ext pair
    constructor
    · intro h
      constructor
      · intro j hj
        simpa [firstTwoRowsEquiv] using h (j.castAdd m) (Set.mem_univ _)
      · intro k hk
        simpa [firstTwoRowsEquiv] using h (k.natAdd 2) (Set.mem_univ _)
    · intro h i hi
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simpa [firstTwoRowsEquiv] using h.1 j (Set.mem_univ _)
      · simpa [firstTwoRowsEquiv] using h.2 k (Set.mem_univ _)
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  exact (Fin.prod_univ_add (fun i => properVectorGaussian n (s i))).symm

theorem properRows_firstTwo_law (m n : ℕ) :
    (Measure.pi (fun _ : Fin (2+m) => properVectorGaussian n)).map
      (firstTwoRowsEquiv m n) =
      (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).prod
        (Measure.pi (fun _ : Fin m => properVectorGaussian n)) := by
  rw [← properRows_firstTwo_inverse_law m n,
    Measure.map_map (firstTwoRowsEquiv m n).measurable
      (firstTwoRowsEquiv m n).symm.measurable]
  have heq : firstTwoRowsEquiv m n ∘ (firstTwoRowsEquiv m n).symm = id := by
    funext rows
    exact (firstTwoRowsEquiv m n).apply_symm_apply rows
  rw [heq, Measure.map_id]

end SchurFormal.Gaussian
