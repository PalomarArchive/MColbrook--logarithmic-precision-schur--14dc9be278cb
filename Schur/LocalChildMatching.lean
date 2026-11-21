module
public import Schur.GlobalSpectralInvariant
public import Schur.SpectralLabels
public section
namespace SchurFormal.LocalChildMatching
set_option backward.isDefEq.respectTransparency false
open MatrixNewton EigenvectorConstruction

theorem local_child_radius (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (K g eta d : ℝ) (hK : 1 ≤ K) (hg : 0 < g) (heta0 : 0 ≤ eta) (hd0 : 0 ≤ d)
    (hd : d ≤ eta/(16*(n : ℝ)*K)) (heta : eta ≤ g/(64*(n : ℝ))) :
    (m : ℝ)*K*d ≤ (g/2)/(16*Real.sqrt (m : ℝ)) ∧
      (m : ℝ)*K*d ≤ eta/16 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnR : (1 : ℝ) ≤ n := by linarith
  have hdn := (le_div_iff₀ (by positivity : 0 < 16*(n : ℝ)*K)).mp hd
  have hmd : (m : ℝ)*K*d ≤ (n : ℝ)*K*d := by gcongr
  have hlast : (m : ℝ)*K*d ≤ eta/16 := by nlinarith
  have hetag := (le_div_iff₀ (by positivity : 0 < 64*(n : ℝ))).mp heta
  have hsqrt0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hsqrtN : Real.sqrt (m : ℝ) ≤ n := by
    have hn2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m),Real.sqrt_nonneg (m : ℝ)]
  have heN := mul_nonneg ((mul_nonneg (Nat.cast_nonneg m) (by linarith : 0 ≤ K)).trans_eq rfl)
    hd0
  have hmul := mul_nonneg heN (sub_nonneg.mpr hsqrtN)
  refine ⟨?_,hlast⟩
  apply (le_div_iff₀ (by positivity : 0 < 16*Real.sqrt (m : ℝ))).mpr
  have hbound : ((m : ℝ)*K*d)*(n : ℝ) ≤ (eta/16)*(n : ℝ) :=
    mul_le_mul_of_nonneg_right hlast (Nat.cast_nonneg n)
  nlinarith

theorem actual_child_matching {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (K g eta d : ℝ) (hK : 1 ≤ K) (hg : 0 < g) (heta0 : 0 ≤ eta) (hd0 : 0 ≤ d)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ)*K)
    (hgap : ∀ i j, i ≠ j → g/2 ≤ ‖lam i-lam j‖)
    (hC : spectralNorm (C-similarDiagonal V lam) ≤ d)
    (hd : d ≤ eta/(16*(n : ℝ)*K)) (heta : eta ≤ g/(64*(n : ℝ))) :
    ∃ (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ),
      C=similarDiagonal W mu ∧ Function.Injective mu ∧
      (∀ i, ‖mu i-lam i‖ ≤ eta/16) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk : 1 ≤ (m : ℝ)*K := by nlinarith
  obtain ⟨hradius,hmatch⟩ := local_child_radius n m hm hmn K g eta d hK hg heta0 hd0 hd heta
  have hsmall : ((m : ℝ)*K)*spectralNorm (C-similarDiagonal V lam) ≤
      (g/2)/(16*Real.sqrt (m : ℝ)) := by
    exact (mul_le_mul_of_nonneg_left hC (by positivity)).trans hradius
  obtain ⟨W,mu,hdiag,hcond,hinj,hlabels,hgaps⟩ := robust_eigenbasis_and_matching
    hm V lam (C-similarDiagonal V lam) ((m : ℝ)*K) (g/2) hmk (by positivity) hV hgap hsmall
  have he : similarDiagonal V lam+(C-similarDiagonal V lam)=C := by abel
  rw [he] at hdiag
  refine ⟨W,mu,hdiag,hinj,?_⟩
  intro i
  have ht := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ (m : ℝ)*K)
  nlinarith [hlabels i]

theorem local_initial_label_distance (x y z : ℂ) (eta : ℝ)
    (hxy : ‖x-y‖ ≤ eta/16) (hyz : ‖y-z‖ ≤ eta/4) : ‖x-z‖ ≤ 5*eta/16 := by
  have ht : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)
  linarith
end SchurFormal.LocalChildMatching
