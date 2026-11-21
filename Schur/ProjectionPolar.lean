module

public import Schur.SpectralNorm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NoncommRing

/-! A dimension-free unitary intertwiner for nearby orthogonal projections.
The positive square root is supplied by the kernel-checked continuous
functional calculus, with no polar-factor existence assumption. -/

public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace SchurFormal.ProjectionPolar

set_option backward.isDefEq.respectTransparency false

@[expose] def katoMap {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :=
  P * Q + (1 - P) * (1 - Q)

theorem katoMap_intertwines {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hPP : P * P = P) (hQQ : Q * Q = Q) : katoMap P Q * Q = P * katoMap P Q := by
  have hPm (X : Matrix (Fin n) (Fin n) ℂ) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
  have hQm (X : Matrix (Fin n) (Fin n) ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hQQ]
  dsimp [katoMap]
  noncomm_ring [hPP, hQQ, hPm, hQm]

theorem katoMap_gram {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hPs : P.conjTranspose = P) (hQs : Q.conjTranspose = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) :
    (katoMap P Q).conjTranspose * katoMap P Q = 1 - (P - Q) * (P - Q) := by
  have hPm (X : Matrix (Fin n) (Fin n) ℂ) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
  have hQm (X : Matrix (Fin n) (Fin n) ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hQQ]
  simp only [katoMap, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPs, hQs]
  noncomm_ring [hPP, hQQ, hPm, hQm]

theorem katoMap_norm_sub_one {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hQs : Q.conjTranspose = Q) (hQQ : Q * Q = Q) :
    ‖katoMap P Q - 1‖ = ‖P - Q‖ := by
  let J : Matrix (Fin n) (Fin n) ℂ := 2 * Q - 1
  have hJs : J.conjTranspose = J := by simp [J, hQs]; noncomm_ring
  have hJ2 : J * J = 1 := by
    dsimp [J]
    have hQm (X : Matrix (Fin n) (Fin n) ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hQQ]
    noncomm_ring [hQQ, hQm]
  have hJu : J ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    constructor <;> simpa only [Matrix.star_eq_conjTranspose, hJs] using hJ2
  have heq : katoMap P Q - 1 = (P - Q) * J := by
    dsimp [katoMap, J]
    noncomm_ring [hQQ]
  rw [heq]
  simpa only [spectralNorm_eq_l2_opNorm] using spectralNorm_mul_unitary (P - Q) J hJu

theorem katoMap_gram_commutes {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hPs : P.conjTranspose = P) (hQs : Q.conjTranspose = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) :
    Commute ((katoMap P Q).conjTranspose * katoMap P Q) Q := by
  rw [katoMap_gram P Q hPs hQs hPP hQQ]
  have hPm (X : Matrix (Fin n) (Fin n) ℂ) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
  have hQm (X : Matrix (Fin n) (Fin n) ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hQQ]
  change (1 - (P - Q) * (P - Q)) * Q = Q * (1 - (P - Q) * (P - Q))
  noncomm_ring [hPP, hQQ, hPm, hQm]

/-- A nearby pair of orthogonal projections is intertwined by an actual
unitary whose distance from the identity is at most eta + eta squared. -/
theorem exists_unitary_intertwiner {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hPs : P.conjTranspose = P) (hQs : Q.conjTranspose = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hclose : ‖P - Q‖ < 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ U * Q = P * U ∧
        ‖U - 1‖ ≤ ‖P - Q‖ + ‖P - Q‖ ^ 2 := by
  let S := katoMap P Q
  let H := S.conjTranspose * S
  let T := CFC.sqrt H
  have hH0 : 0 ≤ H := star_mul_self_nonneg S
  have hD0 : 0 ≤ (P - Q) * (P - Q) := by
    have hs : (P - Q).conjTranspose = P - Q := by simp only [Matrix.conjTranspose_sub, hPs, hQs]
    simpa only [Matrix.star_eq_conjTranspose, hs] using star_mul_self_nonneg (P - Q)
  have hH : H = 1 - (P - Q) * (P - Q) := katoMap_gram P Q hPs hQs hPP hQQ
  have hH1 : H ≤ 1 := by rw [hH]; exact sub_le_self _ hD0
  have hHn : ‖H‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg H hH0).mpr hH1
  have hT0 : 0 ≤ T := CFC.sqrt_nonneg H
  have hT1 : T ≤ 1 := by
    have ht := CFC.sqrt_le_sqrt H 1 hH1
    simpa only [CFC.sqrt_one] using ht
  have hHT : H ≤ T := CStarAlgebra.self_le_sqrt_of_nonneg_of_norm_le_one hH0 hHn
  have hTgap0 : 0 ≤ 1 - T := sub_nonneg.mpr hT1
  have hTgap : ‖1 - T‖ ≤ ‖P - Q‖ ^ 2 := by
    have hle : 1 - T ≤ (P - Q) * (P - Q) := by
      rw [← sub_sub_cancel 1 ((P - Q) * (P - Q)), ← hH]
      exact sub_le_sub_left hHT 1
    calc
      _ ≤ ‖(P - Q) * (P - Q)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hTgap0
      _ ≤ ‖P - Q‖ * ‖P - Q‖ := norm_mul_le _ _
      _ = _ := (pow_two _).symm
  have hSn : ‖S - 1‖ = ‖P - Q‖ := katoMap_norm_sub_one P Q hQs hQQ
  have hSu : IsUnit S := by
    have ht : ‖1 - S‖ < 1 := by rw [norm_sub_rev, hSn]; exact hclose
    have hu := isUnit_one_sub_of_norm_lt_one ht
    simpa only [sub_sub_cancel] using hu
  have hHu : IsUnit H := hSu.star.mul hSu
  have hTu : IsUnit T := (CFC.isUnit_sqrt_iff H hH0).mpr hHu
  have hTstar : IsSelfAdjoint T := by cfc_tac
  change T.conjTranspose = T at hTstar
  have hTiT : T⁻¹ * T = 1 := T.nonsing_inv_mul (T.isUnit_iff_isUnit_det.mp hTu)
  have hTTi : T * T⁻¹ = 1 := T.mul_nonsing_inv (T.isUnit_iff_isUnit_det.mp hTu)
  have hTis : (T⁻¹).conjTranspose = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hTstar]
  have hT2 : T * T = H := CFC.sqrt_mul_sqrt_self H hH0
  let U := S * T⁻¹
  have hUl : U.conjTranspose * U = 1 := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, hTis]
    calc
      _ = T⁻¹ * H * T⁻¹ := by dsimp [H]; simp only [mul_assoc]
      _ = T⁻¹ * (T * T) * T⁻¹ := by rw [hT2]
      _ = 1 := by rw [← mul_assoc, hTiT, one_mul, hTTi]
  have hUr : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hUl
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := ⟨hUl, hUr⟩
  have hTQ : Commute T Q := by
    change Commute (cfcₙ NNReal.sqrt H) Q
    exact (katoMap_gram_commutes P Q hPs hQs hPP hQQ).cfcₙ_nnreal NNReal.sqrt
  have hTiQ : T⁻¹ * Q = Q * T⁻¹ := by
    calc
      _ = T⁻¹ * Q * (T * T⁻¹) := by rw [hTTi, mul_one]
      _ = T⁻¹ * (Q * T) * T⁻¹ := by simp only [mul_assoc]
      _ = T⁻¹ * (T * Q) * T⁻¹ := by rw [hTQ.eq]
      _ = _ := by rw [← mul_assoc, hTiT, one_mul]
  have hUQ : U * Q = P * U := by
    dsimp [U]
    rw [mul_assoc, hTiQ, ← mul_assoc, katoMap_intertwines P Q hPP hQQ, mul_assoc]
  have hUT : U * T = S := by dsimp [U]; rw [mul_assoc, hTiT, mul_one]
  have hUS : ‖U - S‖ ≤ ‖P - Q‖ ^ 2 := by
    have heq : U - S = U * (1 - T) := by rw [mul_sub, mul_one, hUT]
    rw [heq]
    have hn : ‖U * (1 - T)‖ = ‖1 - T‖ := by
      simpa only [spectralNorm_eq_l2_opNorm] using spectralNorm_unitary_mul U (1 - T) hU
    rw [hn]
    exact hTgap
  refine ⟨U, hU, hUQ, ?_⟩
  have ht : ‖U - 1‖ ≤ ‖U - S‖ + ‖S - 1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (U - S) (S - 1)
  rw [hSn] at ht
  linarith

end SchurFormal.ProjectionPolar
