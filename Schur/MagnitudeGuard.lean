module
public import Schur.MatrixEntryBounds
public import Mathlib.Tactic
public section
namespace SchurFormal
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def matrixMagnitudeSafe {n : ℕ}
    (R : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, |(A i j).re| < R^100/4 ∧ |(A i j).im| < R^100/4

@[expose] noncomputable def guardedMatrix {n : ℕ}
    (R : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Option (Matrix (Fin n) (Fin n) ℂ) :=
  if matrixMagnitudeSafe R A then some A else none

theorem magnitude_power_margin (R : ℝ) (hR : 2 ≤ R) : 18*R^2 < R^100/4 := by
  have hpow : (2 : ℝ)^98 ≤ R^98 := pow_le_pow_left₀ (by norm_num) hR 98
  have h98 : 72 < R^98 := by norm_num at hpow; linarith
  have hR2 : 0 < R^2 := by positivity
  have ht := mul_pos hR2 (sub_pos.mpr h98)
  rw [show (100 : ℕ)=2+98 by rfl,pow_add]
  nlinarith

theorem magnitude_envelope_margin (R K B V : ℝ) (hR : 2 ≤ R)
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hV0 : 0 ≤ V)
    (hK : K ≤ R) (hB : B ≤ R) (hV : V ≤ R) :
    10+4*K*B+4*K*V < R^100/4 := by
  have hKB : K*B ≤ R^2 := by
    have ht := mul_le_mul hK hB hB0 (by linarith : 0 ≤ R)
    nlinarith
  have hKV : K*V ≤ R^2 := by
    have ht := mul_le_mul hK hV hV0 (by linarith : 0 ≤ R)
    nlinarith
  have hsum : 10+4*K*B+4*K*V ≤ 18*R^2 := by nlinarith
  exact hsum.trans_lt (magnitude_power_margin R hR)

theorem matrixMagnitudeSafe_of_spectralNorm {n : ℕ}
    (R bound : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : spectralNorm A ≤ bound) (hbound : bound < R^100/4) : matrixMagnitudeSafe R A := by
  intro i j
  have hz := (norm_entry_le_spectralNorm A i j).trans hA
  exact ⟨(Complex.abs_re_le_norm _).trans_lt (hz.trans_lt hbound),
    (Complex.abs_im_le_norm _).trans_lt (hz.trans_lt hbound)⟩

theorem guardedMatrix_of_envelope {n : ℕ}
    (R K B V : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (hR : 2 ≤ R)
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hV0 : 0 ≤ V)
    (hK : K ≤ R) (hB : B ≤ R) (hV : V ≤ R)
    (hA : spectralNorm A ≤ 10+4*K*B+4*K*V) : guardedMatrix R A=some A := by
  have h := matrixMagnitudeSafe_of_spectralNorm R _ A hA
    (magnitude_envelope_margin R K B V hR hK0 hB0 hV0 hK hB hV)
  simp [guardedMatrix,h]
end SchurFormal
