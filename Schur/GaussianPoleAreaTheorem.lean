module

public import Schur.GaussianPoleLiminf
public import Schur.GaussianPoleGeometry
public import Schur.RobustEigenbasis

/-! The complete finite-pole lower limit and its actual matrix-resolvent instance. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator
open SchurFormal.MatrixNewton

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem finitePole_area_liminf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ι → ℂ) (residue : ι → E) (F : ℂ → E)
    (hinj : Function.Injective lam) (hlam : ∀ i, ‖lam i‖ ≤ 2)
    (hF : ∀ z, (∀ i, z ≠ lam i) → F z = ∑ i, (z - lam i)⁻¹ • residue i)
    (eps : ℕ → ℝ) (heps : ∀ k, 0 < eps k) (hzero : Tendsto eps atTop (nhds 0)) :
    ENNReal.ofReal (∑ i, ‖residue i‖ ^ 2) ≤
      liminf (fun k => ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
        volume ({z | 1 / eps k < ‖F z‖} ∩ Metric.ball 0 3)) atTop := by
  obtain ⟨rho, hrho, hsep⟩ := exists_finite_separation_radius lam hinj
  obtain ⟨b, hb, hrem⟩ := exists_uniform_finitePole_remainder lam residue rho hrho hsep
  exact finitePole_area_liminf_of_data lam residue F b rho hb hrho hlam hsep hF hrem
    eps heps hzero

theorem eigenvalue_norm_le_similarDiagonal {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (i : Fin n) :
    ‖lam i‖ ≤ spectralNorm (similarDiagonal V lam) := by
  let : Nonempty (Fin n) := ⟨i⟩
  have h := spectrum.norm_le_norm_of_mem
    (EigenvectorConstruction.similarDiagonal_eigenvalue_mem_spectrum V lam i)
  simpa only [← spectralNorm_eq_l2_opNorm] using h

theorem resolventColumn_area_liminf {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (hinj : Function.Injective lam) (hnorm : spectralNorm (similarDiagonal V lam) ≤ 2)
    (j : Fin n) (eps : ℕ → ℝ) (heps : ∀ k, 0 < eps k)
    (hzero : Tendsto eps atTop (nhds 0)) :
    ENNReal.ofReal (∑ i, ‖resolventResidue V i j‖ ^ 2) ≤
      liminf (fun k => ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
        volume ({z : ℂ | 1 / eps k <
          ‖inverseColumn (z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam) j‖} ∩
            Metric.ball 0 3)) atTop := by
  exact finitePole_area_liminf lam (fun i => resolventResidue V i j)
    (fun z => inverseColumn (z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam) j)
    hinj (fun i => (eigenvalue_norm_le_similarDiagonal V lam i).trans hnorm)
    (fun z hz => resolventColumn_partialFractions V lam z hz j) eps heps hzero

#print axioms finitePole_area_liminf
#print axioms eigenvalue_norm_le_similarDiagonal
#print axioms resolventColumn_area_liminf

end SchurFormal.Gaussian
