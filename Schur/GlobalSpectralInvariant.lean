module
public import Schur.SpectralHalfLabels
public import Schur.RobustEigenbasis
public section
open scoped Matrix
namespace SchurFormal.GlobalSpectralInvariant
set_option backward.isDefEq.respectTransparency false
open MatrixNewton EigenvectorConstruction SpectralHalfLabels BlockCompression ProjectorConditioning

theorem global_robust_radius (n : ℕ) (hn : 0 < n) (sigma K g mu : ℝ)
    (hsigma : Real.sqrt (n : ℝ) ≤ sigma) (hK : 1 ≤ K) (hg : 0 < g) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ g/(32*sigma*K)) :
    K*mu ≤ g/(16*Real.sqrt (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hsigma0 : 0 < sigma := lt_of_lt_of_le hsqrt hsigma
  have hprod := (le_div_iff₀ (by positivity : 0 < 32*sigma*K)).mp hmu
  apply (le_div_iff₀ (by positivity : 0 < 16*Real.sqrt (n : ℝ))).mpr
  have hnon := mul_nonneg (mul_nonneg (by linarith : 0 ≤ K) hmu0) (sub_nonneg.mpr hsigma)
  nlinarith

theorem global_spectral_data {n : ℕ} (hn : 0 < n)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n → ℂ)
    (W F S : Matrix (Fin n) (Fin n) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hS : S=W.conjTranspose*(similarDiagonal V0 lam0+F)*W)
    (K0 g0 sigma mu eta : ℝ) (hK0 : 1 ≤ K0) (hg0 : 0 < g0)
    (hsigma : Real.sqrt (n : ℝ) ≤ sigma) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ g0/(32*sigma*K0)) (hlabel : mu ≤ eta/(4*K0))
    (hV0 : spectralNorm (V0 : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V0 : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K0)
    (hgap0 : ∀ i j, i ≠ j → g0 ≤ ‖lam0 i-lam0 j‖)
    (hF : spectralNorm F ≤ mu) :
    ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
      S=similarDiagonal V lam ∧
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*K0 ∧
      Function.Injective lam ∧
      (∀ i, ‖lam i-lam0 i‖ ≤ eta/4) ∧
      (∀ i j, i ≠ j → g0/2 ≤ ‖lam i-lam j‖) := by
  have hsmall : K0*spectralNorm F ≤ g0/(16*Real.sqrt (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hF (by linarith)).trans
      (global_robust_radius n hn sigma K0 g0 mu hsigma hK0 hg0 hmu0 hmu)
  obtain ⟨V1,lam,hM,hcond,hinj,hmatch,hgap⟩ :=
    robust_eigenbasis_and_matching hn V0 lam0 F K0 g0 hK0 hg0 hV0 hgap0 hsmall
  obtain ⟨V,hfamily,hcondV⟩ := unitary_similarity_diagonalizer W hW V1
  refine ⟨V,lam,?_,?_,hinj,?_,hgap⟩
  · rw [hS,hM]
    exact (hfamily lam).symm
  · rw [hcondV]
    exact hcond
  · intro i
    have ht := (le_div_iff₀ (by positivity : 0 < 4*K0)).mp hlabel
    have hm := mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ K0)
    nlinarith [hmatch i]

theorem current_block_spectral_data {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam lam0 : Fin n → ℂ)
    (K0 g0 eta : ℝ) (hK0 : 1 ≤ K0)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*K0)
    (hlam : Function.Injective lam)
    (hgap : ∀ i j, i ≠ j → g0/2 ≤ ‖lam i-lam j‖)
    (hmatch : ∀ i, ‖lam i-lam0 i‖ ≤ eta/4)
    (b : Fin n → ℕ) (a : ℕ) (e : {i : Fin n // b i=a} ≃ Fin m)
    (htri : (similarDiagonal V lam).BlockTriangular b) :
    ∃ (U : (Matrix (Fin m) (Fin m) ℂ)ˣ) (nu : Fin m → ℂ) (k : Fin m → Fin n),
      reindexedBlock b a e (similarDiagonal V lam)=similarDiagonal U nu ∧
      spectralNorm (U : Matrix (Fin m) (Fin m) ℂ) *
        spectralNorm ((U : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ 3*(n : ℝ)*K0 ∧
      Function.Injective k ∧ (∀ j, nu j=lam (k j)) ∧
      (∀ j, ‖nu j-lam0 (k j)‖ ≤ eta/4) ∧
      (∀ i j, i ≠ j → g0/2 ≤ ‖nu i-nu j‖) := by
  obtain ⟨U,nu,hnu,hC,hcond⟩ := diagonal_block_conditioning hn hm V lam hlam (3*K0)
    (by linarith) hV b a e htri
  have hex (j : Fin m) : ∃ i, nu j=lam i := by
    have ht := unitary_block_eigenvalue_label hm V lam (1 : Matrix (Fin n) (Fin n) ℂ)
      (one_mem _) b a e (by simpa only [Matrix.conjTranspose_one,one_mul,mul_one] using htri)
      U nu (by simpa only [Matrix.conjTranspose_one,one_mul,mul_one] using hC) j
    exact ht
  choose k hk using hex
  have hki : Function.Injective k := by
    intro i j hij
    apply hnu
    rw [hk i,hk j,hij]
  refine ⟨U,nu,k,hC,?_,hki,hk,?_,?_⟩
  · have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have ht := mul_le_mul_of_nonneg_right hmnR (by linarith : 0 ≤ 3*K0)
    nlinarith
  · intro j
    rw [hk j]
    exact hmatch _
  · intro i j hij
    rw [hk i,hk j]
    exact hgap _ _ (fun h => hij (hki h))
end SchurFormal.GlobalSpectralInvariant
