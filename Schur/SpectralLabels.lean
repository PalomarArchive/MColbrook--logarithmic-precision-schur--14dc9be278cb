module

public import Schur.RobustEigenbasis

/-! Uniqueness of separated spectral labels, including the local/global
comparison used in the level invariant. -/

public section

namespace SchurFormal.EigenvectorConstruction

set_option backward.isDefEq.respectTransparency false

open MatrixNewton

theorem spectral_label_unique {n : ℕ} (lam : Fin n → ℂ) (g r s : ℝ)
    (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i - lam j‖) (hrad : r + s < g)
    (z : ℂ) (i j : Fin n) (hi : ‖z - lam i‖ ≤ r) (hj : ‖z - lam j‖ ≤ s) : i = j := by
  by_contra hne
  have ht : ‖lam i - lam j‖ ≤ ‖lam i - z‖ + ‖z - lam j‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (lam i - z) (z - lam j)
  rw [norm_sub_rev (lam i) z] at ht
  have hg := hgap i j hne
  linarith

theorem local_global_label_agree {n : ℕ} (lam : Fin n → ℂ) (g eta : ℝ)
    (hg : 0 < g) (heta : 0 ≤ eta) (hetag : eta ≤ g)
    (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i - lam j‖)
    (z : ℂ) (i j : Fin n)
    (hi : ‖z - lam i‖ ≤ 5 * eta / 16) (hj : ‖z - lam j‖ ≤ eta / 4) : i = j := by
  exact spectral_label_unique lam g (5 * eta / 16) (eta / 4) hgap (by linarith) z i j hi hj

/-- The robust-basis result also has exactly one original label in every
Bauer--Fike disk, with no multiplicity or matching premise. -/
theorem robust_eigenbasis_and_unique_matching {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (F : Matrix (Fin n) (Fin n) ℂ) (K g : ℝ) (hK : 1 ≤ K) (hg : 0 < g)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i - lam j‖)
    (hsmall : K * spectralNorm F ≤ g / (16 * Real.sqrt (n : ℝ))) :
    ∃ (W : (Matrix (Fin n) (Fin n) ℂ)ˣ) (mu : Fin n → ℂ),
      similarDiagonal V lam + F = similarDiagonal W mu ∧
      spectralNorm (W : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((W : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3 * K ∧
      Function.Injective mu ∧
      (∀ i, ‖mu i - lam i‖ ≤ K * spectralNorm F ∧
        ∀ j, ‖mu i - lam j‖ ≤ K * spectralNorm F → j = i) ∧
      (∀ i j, i ≠ j → g / 2 ≤ ‖mu i - mu j‖) := by
  obtain ⟨W, mu, hd, hc, hinj, hm, hgapmu⟩ :=
    robust_eigenbasis_and_matching hn V lam F K g hK hg hV hgap hsmall
  have ht := (small_perturbation_ratio hn (K * spectralNorm F) g
    (mul_nonneg (by linarith) (spectralNorm_nonneg F)) hg hsmall).1
  have he : K * spectralNorm F ≤ g / 16 := by
    have ht' := (div_le_iff₀ hg).mp ht
    linarith
  refine ⟨W, mu, hd, hc, hinj, ?_, hgapmu⟩
  intro i
  refine ⟨hm i, ?_⟩
  intro j hj
  exact (spectral_label_unique lam g (K * spectralNorm F) (K * spectralNorm F)
    hgap (by linarith) (mu i) i j (hm i) hj).symm

end SchurFormal.EigenvectorConstruction
