module

public import Schur.SpectralNorm
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-! Terminal norm estimates against the original input. The subdivision
invariant and accumulated-basis estimate must still be established by the
algorithm proof. These results perform the final matrix algebra and retain
the manuscript's error allocations. -/

public section

namespace SchurFormal

open scoped Matrix Matrix.Norms.L2Operator

theorem orthogonality_from_distance {n : ℕ} (U Q : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hU : U.conjTranspose * U = 1)
    (hUnorm : spectralNorm U ≤ 1) (hQ : spectralNorm (Q - U) ≤ ε) :
    spectralNorm (Q.conjTranspose * Q - 1) ≤ 2 * ε + ε ^ 2 := by
  have hid : Q.conjTranspose * Q - 1 =
      (Q - U).conjTranspose * U + U.conjTranspose * (Q - U) +
        (Q - U).conjTranspose * (Q - U) := by
    rw [← hU, Matrix.conjTranspose_sub]
    noncomm_ring
  rw [hid]
  simp only [spectralNorm_eq_l2_opNorm] at hUnorm hQ ⊢
  calc
    _ ≤ ‖(Q - U).conjTranspose * U‖ + ‖U.conjTranspose * (Q - U)‖ +
        ‖(Q - U).conjTranspose * (Q - U)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖(Q - U).conjTranspose‖ * ‖U‖ + ‖U.conjTranspose‖ * ‖Q - U‖ +
        ‖(Q - U).conjTranspose‖ * ‖Q - U‖ :=
      add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)
    _ = ‖Q - U‖ * ‖U‖ + ‖U‖ * ‖Q - U‖ + ‖Q - U‖ * ‖Q - U‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    _ ≤ ε * 1 + 1 * ε + ε * ε := by gcongr
    _ = 2 * ε + ε ^ 2 := by ring

theorem conjugation_from_distance {n : ℕ} (U Q T : Matrix (Fin n) (Fin n) ℂ)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hUnorm : spectralNorm U ≤ 1) (hQ : spectralNorm (Q - U) ≤ ε)
    (hT : spectralNorm T ≤ t) :
    spectralNorm (Q * T * Q.conjTranspose - U * T * U.conjTranspose) ≤
      t * ε * (2 + ε) := by
  have hid : Q * T * Q.conjTranspose - U * T * U.conjTranspose =
      (Q - U) * T * Q.conjTranspose + U * T * (Q - U).conjTranspose := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  simp only [spectralNorm_eq_l2_opNorm] at hUnorm hQ hT ⊢
  have hQnorm : ‖Q‖ ≤ 1 + ε := by
    have h := norm_add_le (Q - U) U
    simp only [sub_add_cancel] at h
    linarith
  rw [hid]
  calc
    _ ≤ ‖(Q - U) * T * Q.conjTranspose‖ + ‖U * T * (Q - U).conjTranspose‖ :=
      norm_add_le _ _
    _ ≤ (‖Q - U‖ * ‖T‖) * ‖Q.conjTranspose‖ +
        (‖U‖ * ‖T‖) * ‖(Q - U).conjTranspose‖ := by
      apply add_le_add
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖Q - U‖ * ‖T‖) * ‖Q‖ + (‖U‖ * ‖T‖) * ‖Q - U‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    _ ≤ (ε * t) * (1 + ε) + (1 * t) * ε := by gcongr
    _ = t * ε * (2 + ε) := by ring

theorem terminalInvariant_transport {n : ℕ}
    (U M F T : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * U.conjTranspose = 1)
    (hT : T = U.conjTranspose * (M + F) * U) :
    U * T * U.conjTranspose = M + F := by
  rw [hT]
  calc
    _ = (U * U.conjTranspose) * (M + F) * (U * U.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = M + F := by rw [hU]; simp

theorem terminalOriginalInput_error {n : ℕ}
    (A U M F T : Matrix (Fin n) (Fin n) ℂ)
    (a f : ℝ) (hA : spectralNorm (A - M) ≤ a) (hF : spectralNorm F ≤ f)
    (hU : U * U.conjTranspose = 1)
    (hT : T = U.conjTranspose * (M + F) * U) :
    spectralNorm (A - U * T * U.conjTranspose) ≤ a + f := by
  rw [terminalInvariant_transport U M F T hU hT]
  have hid : A - (M + F) = (A - M) - F := by abel
  rw [hid]
  exact (spectralNorm_sub_le _ _).trans (add_le_add hA hF)

theorem terminalJointErrors {n : ℕ}
    (A U M F Q T : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hUleft : U.conjTranspose * U = 1) (hUright : U * U.conjTranspose = 1)
    (hUnorm : spectralNorm U ≤ 1)
    (hA : spectralNorm (A - M) ≤ δ / 3)
    (hF : spectralNorm F ≤ δ / 12)
    (hT : T = U.conjTranspose * (M + F) * U)
    (hTnorm : spectralNorm T ≤ 3)
    (hQ : spectralNorm (Q - U) ≤ δ / 256) :
    spectralNorm (A - Q * T * Q.conjTranspose) < δ ∧
      spectralNorm (Q.conjTranspose * Q - 1) < δ := by
  have hcenter := terminalOriginalInput_error A U M F T _ _ hA hF hUright hT
  have hconj := conjugation_from_distance U Q T (δ / 256) 3
    (by positivity) (by norm_num) hUnorm hQ hTnorm
  have horth := orthogonality_from_distance U Q (δ / 256)
    (by positivity) hUleft hUnorm hQ
  have hid : A - Q * T * Q.conjTranspose =
      (A - U * T * U.conjTranspose) -
        (Q * T * Q.conjTranspose - U * T * U.conjTranspose) := by abel
  have htriangle : spectralNorm (A - Q * T * Q.conjTranspose) ≤
      δ / 3 + δ / 12 + 3 * (δ / 256) * (2 + δ / 256) := by
    rw [hid]
    exact (spectralNorm_sub_le _ _).trans (add_le_add hcenter hconj)
  have hδsq : δ ^ 2 < δ / 2 := by nlinarith
  constructor <;> nlinarith

/-- The terminal estimates with the unitary comparison expressed as group membership. -/
theorem terminalJointErrors_of_unitary {n : ℕ} (hn : 0 < n)
    (A U M F Q T : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hA : spectralNorm (A - M) ≤ δ / 3)
    (hF : spectralNorm F ≤ δ / 12)
    (hT : T = U.conjTranspose * (M + F) * U)
    (hTnorm : spectralNorm T ≤ 3)
    (hQ : spectralNorm (Q - U) ≤ δ / 256) :
    spectralNorm (A - Q * T * Q.conjTranspose) < δ ∧
      spectralNorm (Q.conjTranspose * Q - 1) < δ := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hUleft : U.conjTranspose * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUright : U * U.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUnorm : spectralNorm U ≤ 1 := by
    have h := spectralNorm_unitary_mul U (1 : Matrix (Fin n) (Fin n) ℂ) hU
    simpa only [Matrix.mul_one, spectralNorm_one] using h.le
  exact terminalJointErrors A U M F Q T δ hδ hδ1 hUleft hUright hUnorm hA hF hT hTnorm hQ


end SchurFormal
