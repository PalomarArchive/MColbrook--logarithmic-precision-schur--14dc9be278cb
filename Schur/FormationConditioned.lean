module
public import Schur.FormationFinal
public import Schur.GaussianRegularization
public import Schur.RobustEigenbasis
public section
namespace SchurFormal
open Gaussian MatrixNewton EigenvectorConstruction
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem formationInput_conditioned {n : ℕ} (hn : 0<n) (b : ℕ) (hb : 2 ≤ b)
    (A G Ghat : Matrix (Fin n) (Fin n) ℂ) (q sigma W gamma zeta nu delta t r : ℝ)
    (hA : spectralNorm A ≤ 1) (hq : q ≤ 1/4)
    (hD : (n : ℝ)^2*roundingUnit b ≤ q)
    (hsigma : Real.sqrt (n : ℝ) ≤ sigma) (hW : 1 ≤ W) (hgamma : 0<gamma)
    (hzeta : 0 ≤ zeta) (hzeta1 : zeta ≤ 1/4) (hnu : 0<nu)
    (hdelta : 0<delta) (hdelta1 : delta<1/2)
    (hG : ∀ i j,‖G i j‖ ≤ W) (hSample : ∀ i j,‖Ghat i j-G i j‖ ≤ zeta)
    (hformation : q ≤ nu/(64*sigma*(1+gamma*W)))
    (hsampling : zeta ≤ nu/(8*gamma*sigma))
    (hnuDelta : nu ≤ delta/48)
    (hnuGap : nu ≤ r/(32*sigma*t))
    (hAmplitude : gamma*((n : ℝ)*W) ≤ delta/16)
    (ht : 1 ≤ t) (hr : 0<r)
    (hRegular : HasSeparatedConditionedSimpleBasis
      (A+(((gamma/Real.sqrt (n : ℝ) : ℝ) : ℂ)•G)) t r) :
    ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
      formationInput b gamma A Ghat=similarDiagonal V lam ∧
      spectralNorm (similarDiagonal V lam) ≤ 3/2 ∧
      spectralNorm (A-similarDiagonal V lam) ≤ delta/3 ∧
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*t ∧
      Function.Injective lam ∧
      ∀ i j,i ≠ j → r/2 ≤ ‖lam i-lam j‖ := by
  let M:=A+(((gamma/Real.sqrt (n : ℝ) : ℝ) : ℂ)•G)
  let Mhat:=formationInput b gamma A Ghat
  let F:=Mhat-M
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hnR
  have hroot : 0<Real.sqrt (n : ℝ) := by linarith
  have hsigma0 : 0<sigma := hroot.trans_le hsigma
  have ht0 : 0<t := by linarith
  have hError : spectralNorm F ≤ nu := formationInput_prescribed b hb hn A G Ghat
    q sigma W gamma zeta nu hA hq hD hsigma hW hgamma hzeta hzeta1 hnu
    hG hSample hformation hsampling
  have hSmall : t*spectralNorm F ≤ r/(16*Real.sqrt (n : ℝ)) := by
    calc
      _  ≤  t*nu := mul_le_mul_of_nonneg_left hError ht0.le
      _  ≤  r/(32*sigma) := by
        have h:nu*(32*sigma*t) ≤ r :=
          (le_div_iff₀ (by positivity : 0<32*sigma*t)).mp hnuGap
        apply (le_div_iff₀ (by positivity : 0<32*sigma)).mpr
        nlinarith
      _  ≤  _ := div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith)
  obtain ⟨V0,lam0,hinj,hM,hV,hGap⟩:=hRegular
  change M=similarDiagonal V0 lam0 at hM
  have hTransfer : similarDiagonal V0 lam0+F=Mhat := by rw [←hM]; dsimp [F]; abel
  obtain ⟨V,lam,hdiag,hcond,hlam,hmatch,hgap⟩:=
    robust_eigenbasis_and_matching hn V0 lam0 F t r ht hr hV hGap hSmall
  have hdiag' : Mhat=similarDiagonal V lam := hTransfer.symm.trans hdiag
  have hNoise : spectralNorm (M-A) ≤ delta/16 := by
    have hGnorm:=spectralNorm_le_card_mul_entry_bound G W (by linarith) hG
    have hcoef : 0 ≤ gamma/Real.sqrt (n : ℝ) := by positivity
    have hcoef1 : gamma/Real.sqrt (n : ℝ) ≤ gamma := div_le_self hgamma.le hroot1
    have hid : M-A=(((gamma/Real.sqrt (n : ℝ) : ℝ) : ℂ)•G) := by dsimp [M]; abel
    rw [hid,spectralNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcoef]
    exact (mul_le_mul hcoef1 hGnorm (spectralNorm_nonneg G) hgamma.le).trans hAmplitude
  have hMA : spectralNorm (A-M)=spectralNorm (M-A) := by
    simp only [spectralNorm_eq_l2_opNorm,norm_sub_rev]
  have hMF : spectralNorm (M-Mhat)=spectralNorm F := by
    simp only [F,spectralNorm_eq_l2_opNorm,norm_sub_rev]
  have hAError:=spectralNorm_difference_triangle A M Mhat
  rw [hMA,hMF] at hAError
  have hNorm:=spectralNorm_add_le (Mhat-A) A
  rw [sub_add_cancel] at hNorm
  have hReverse : spectralNorm (Mhat-A)=spectralNorm (A-Mhat) := by
    simp only [spectralNorm_eq_l2_opNorm,norm_sub_rev]
  rw [hReverse] at hNorm
  refine ⟨V,lam,hdiag',?_,?_,hcond,hlam,hgap⟩
  · rw [←hdiag']
    nlinarith
  · rw [←hdiag']
    linarith

end SchurFormal
