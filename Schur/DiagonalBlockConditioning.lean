module

public import Schur.SpectralProjectorPolynomials
public import Schur.ReindexedBlock
public import Schur.GaussianDiagonalSpectrum
public import Schur.GaussianEigenbasis

/-! The full matrix's spectral projectors control those of every diagonal
block directly, without multiplying a condition bound at successive levels. -/

public section

open Polynomial

namespace SchurFormal.ProjectorConditioning

set_option backward.isDefEq.respectTransparency false

open MatrixNewton BlockCompression EigenvectorConstruction BauerFike

theorem child_basisProjector_eq_compression {n m : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m)
    (hS : (similarDiagonal V lam).BlockTriangular b)
    (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ)
    (hC : reindexedBlock b a e (similarDiagonal V lam) = similarDiagonal W mu)
    (k : Fin m → Fin n) (hkinj : Function.Injective k) (hlabels : ∀ j, mu j = lam (k j)) (j : Fin m) :
    basisProjector W j = reindexedBlock b a e (basisProjector V (k j)) := by
  classical
  let p := Lagrange.basis Finset.univ lam (k j)
  have hCp : aeval (reindexedBlock b a e (similarDiagonal V lam)) p = basisProjector W j := by
    rw [hC, aeval_similarDiagonal]
    unfold basisProjector
    congr 1
    funext l
    change p.eval (mu l) = (Pi.single j (1 : ℂ) : Fin m → ℂ) l
    rw [hlabels l, lagrange_eval_selector lam hlam (k j) (k l)]
    by_cases hl : l = j
    · subst l
      simp
    · have hkl : k l ≠ k j := fun h => hl (hkinj h)
      simp [Pi.single_apply, hl, hkl, eq_comm]
  calc
    _ = aeval (reindexedBlock b a e (similarDiagonal V lam)) p := hCp.symm
    _ = reindexedBlock b a e (aeval (similarDiagonal V lam) p) :=
      (reindexedBlock_aeval b a e _ hS p).symm
    _ = _ := by rw [aeval_lagrange_basisProjector V lam hlam (k j)]

theorem diagonal_block_conditioning_with_eigenbasis {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (K : ℝ) (hK : 1 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (b : Fin n → ℕ) (a : ℕ) (e : {i : Fin n // b i = a} ≃ Fin m)
    (hS : (similarDiagonal V lam).BlockTriangular b)
    (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ)
    (hC : reindexedBlock b a e (similarDiagonal V lam) = similarDiagonal W mu) :
    ∃ W0 : (Matrix (Fin m) (Fin m) ℂ)ˣ,
      reindexedBlock b a e (similarDiagonal V lam) = similarDiagonal W0 mu ∧
      spectralNorm (W0 : Matrix (Fin m) (Fin m) ℂ) *
        spectralNorm ((W0 : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ) * K := by
  classical
  have hsep := reindexedBlock_charpoly_separable b a e hm _ hS
    (Gaussian.similarDiagonal_charpoly_separable V lam hlam)
  have hmu : Function.Injective mu := (Gaussian.similarDiagonal_charpoly_separable_iff W mu).mp (hC ▸ hsep)
  have hex (j : Fin m) : ∃ i : Fin n, mu j = lam i := by
    have hz : mu j ∈ spectrum ℂ (reindexedBlock b a e (similarDiagonal V lam)) := by
      rw [hC]
      exact similarDiagonal_eigenvalue_mem_spectrum W mu j
    have hfull := reindexedBlock_spectrum_subset b a e hm _ hS hz
    obtain ⟨i, hi⟩ := bauerFike_spectrum_inclusion hn V lam K hK hV 0 (mu j)
      (by simpa only [add_zero] using hfull)
    refine ⟨i, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    have ht : ‖mu j - lam i‖ ≤ 0 := by simpa only [spectralNorm_zero, mul_zero] using hi
    exact le_antisymm ht (norm_nonneg _)
  choose k hk using hex
  have hkinj : Function.Injective k := by
    intro i j hij
    apply hmu
    rw [hk i, hk j, hij]
  have hproj (j : Fin m) : spectralNorm (basisProjector W j) ≤ K := by
    rw [child_basisProjector_eq_compression V lam hlam b a e hS W mu hC k hkinj hk j]
    apply (reindexedBlock_norm_le b a e _).trans
    have ht := spectralNorm_similarDiagonal_le V (Pi.single (k j) 1) K 1 zero_le_one hV
      (fun i => by by_cases hi : i = k j <;> simp [Pi.single_apply, hi, eq_comm])
    simpa only [basisProjector, mul_one] using ht
  obtain ⟨W0, hfamily, hcond⟩ := eigenbasis_condition_of_projectors W K (by linarith) hproj
  exact ⟨W0, hC.trans (hfamily mu).symm, hcond⟩

end SchurFormal.ProjectorConditioning

namespace SchurFormal.ProjectorConditioning

open MatrixNewton BlockCompression

theorem diagonal_block_conditioning {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (K : ℝ) (hK : 1 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (b : Fin n → ℕ) (a : ℕ) (e : {i : Fin n // b i = a} ≃ Fin m)
    (hS : (similarDiagonal V lam).BlockTriangular b) :
    ∃ (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ),
      Function.Injective mu ∧
      reindexedBlock b a e (similarDiagonal V lam) = similarDiagonal W mu ∧
      spectralNorm (W : Matrix (Fin m) (Fin m) ℂ) *
        spectralNorm ((W : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ) * K := by
  have hsep := reindexedBlock_charpoly_separable b a e hm _ hS
    (Gaussian.similarDiagonal_charpoly_separable V lam hlam)
  obtain ⟨W, mu, hmu, hC⟩ := Gaussian.exists_simple_diagonalization_of_charpoly_separable
    (reindexedBlock b a e (similarDiagonal V lam)) hsep
  obtain ⟨W0, hC0, hcond⟩ := diagonal_block_conditioning_with_eigenbasis hn hm V lam hlam
    K hK hV b a e hS W mu hC
  exact ⟨W0, mu, hmu, hC0, hcond⟩

end SchurFormal.ProjectorConditioning
