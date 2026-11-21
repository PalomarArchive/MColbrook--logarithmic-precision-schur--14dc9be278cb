module

public import Schur.InverseKernelFinal
public import Schur.ConcreteNewtonStep

/-! Explicit exceptional returns for the finite QR and inverse recurrences.
A zero active column is skipped. Every potentially zero divisor is tested
before its dependent normalisation or substitution is evaluated. -/

public section
namespace SchurFormal

set_option backward.isDefEq.respectTransparency false
open WithLp
attribute [local instance] Classical.propDecidable

@[expose] noncomputable def qrHouseholderStepSafe (b : ℕ) {n : ℕ}
    (k : Fin n) (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  let x := qrTailPart k (qrColumn R k)
  qrRoundedNorm b (List.ofFn (ofLp x)) = 0 ∨
    qrRoundedNorm b (List.ofFn (ofLp (qrRoundedHouseholderVector b k x))) ≠ 0

@[expose] noncomputable def qrHouseholderCheckedStates (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : ℕ →
      Option (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)
  | 0 => some (Y, 1)
  | k + 1 => do
    let previous ← qrHouseholderCheckedStates b Y k
    if hk : k < n then
      let j : Fin n := ⟨k, hk⟩
      if qrHouseholderStepSafe b j previous.1 then
        let x := qrTailPart j (qrColumn previous.1 j)
        some (qrRoundedRStep b j previous.1,
          qrRoundedHouseholderMatrixApply b j x previous.2)
      else none
    else some previous

@[expose] noncomputable def qrHouseholderChecked (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) :
      Option (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
  (qrHouseholderCheckedStates b Y n).map (fun p => (p.2.conjTranspose, p.1))

@[expose] noncomputable def inverseQRChecked (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : Option (Matrix (Fin n) (Fin n) ℂ) := do
  let previous ← qrHouseholderCheckedStates b Y n
  if ∀ i : Fin n, qrRoundedAbsSq b (previous.1 i i) ≠ 0 then
    some (inverseTriangularMatrix b n previous.1 previous.2)
  else none

theorem qrHouseholderStepSafe_of_small (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128)
    (k : Fin n) (R : Matrix (Fin n) (Fin n) ℂ) :
    qrHouseholderStepSafe b k R := by
  let x := qrTailPart k (qrColumn R k)
  change qrRoundedNorm b (List.ofFn (ofLp x)) = 0 ∨ _
  by_cases hx : x = 0
  · left
    exact (qrRoundedNorm_ofFn_zero_iff b hb x).mpr hx
  · right
    exact (qrRoundedNorm_ofFn_zero_iff b hb
      (qrRoundedHouseholderVector b k x)).not.mpr
      (qrRoundedHouseholderVector_ne_zero b hb k x hx hsmall)

theorem qrHouseholderCheckedStates_eq (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128)
    (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    qrHouseholderCheckedStates b Y k = some (qrHouseholderStates b Y k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < n
    · simp [qrHouseholderCheckedStates, ih, hk, qrHouseholderStepSafe_of_small b hb hsmall,
        qrHouseholderStates]
    · simp [qrHouseholderCheckedStates, ih, hk, qrHouseholderStates]

theorem qrHouseholderChecked_eq (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    qrHouseholderChecked b Y = some (qrHouseholderQ b Y, qrHouseholderR b Y) := by
  simp only [qrHouseholderChecked, qrHouseholderCheckedStates_eq b hb hsmall,
    Option.map_some, qrHouseholderQ, qrHouseholderR]

theorem inverseQRChecked_eq (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    inverseQRChecked b Y = some (inverseQR b Y) := by
  have hplain := (inverseCondition_smallness b n hn _
    (inverseCondition_ge_one hn Y hY) hkernel).1
  have hsmall := (qrKernel_roundingUnit_small b n hn hplain).trans
    (by norm_num : (1 / 1024 : ℝ) ≤ 1 / 128)
  have hR := qrHouseholderR_isUnit b hb hn Y hY hkernel
  have hdiag := inverseUpperTriangular_diag_nonzero _ hR
    (qrHouseholderR_upperTriangular b Y)
  have hguard : ∀ i : Fin n, qrRoundedAbsSq b ((qrHouseholderStates b Y n).1 i i) ≠ 0 := by
    intro i
    exact inverseComplexDiv_den_nonzero b hb _ (hdiag i)
  simp [inverseQRChecked, qrHouseholderCheckedStates_eq b hb hsmall,
    hguard, inverseQR, qrHouseholderR]

end SchurFormal
