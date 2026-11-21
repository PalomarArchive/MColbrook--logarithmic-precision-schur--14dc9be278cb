module

public import Schur.RoundedSum
public import Schur.MatrixRounding
public import Mathlib.Data.List.OfFn

/-! The trace is accumulated by actual rounded real additions. Its error
is controlled by the printed common arithmetic budget. -/

public section

namespace SchurFormal.RoundedSum

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def traceComplexInputs {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : List ℂ :=
  List.ofFn (fun i => ((A i i).re : ℂ))

@[expose] noncomputable def roundedTrace (b : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  roundedRealSum b (List.ofFn (fun i => (A i i).re)).reverse

theorem roundedTrace_eq_complex (b : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    roundedTrace b A = (roundedSum b (traceComplexInputs A).reverse).re := by
  rw [roundedTrace, ← roundedSum_ofReal_re]
  simp only [traceComplexInputs, List.map_reverse, List.map_ofFn]
  rfl

theorem trace_inputs_exact {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (exactSum (traceComplexInputs A).reverse).re = A.trace.re := by
  simp only [exactSum_eq_sum, traceComplexInputs, List.sum_reverse, Matrix.trace]
  rw [List.sum_ofFn]
  change Complex.reCLM (∑ i : Fin m, ((A i i).re : ℂ)) = Complex.reCLM (∑ i : Fin m, A i i)
  rw [map_sum, map_sum]
  rfl

theorem trace_inputs_weight {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    sumWeight (traceComplexInputs A).reverse ≤ (m : ℝ) * spectralNorm A := by
  simp only [sumWeight_eq_sum, traceComplexInputs, List.map_reverse, List.sum_reverse,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  calc
    _ ≤ ∑ _i : Fin m, spectralNorm A := Finset.sum_le_sum (fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (A i i)).trans (norm_entry_le_spectralNorm A i i))
    _ = _ := by simp

theorem roundedTrace_error (b : ℕ) (hb : 2 ≤ b) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (hsmall : (m : ℝ) * roundingUnit b ≤ 1 / 4) :
    |roundedTrace b A - A.trace.re| ≤ 16 * (m : ℝ)^2 * roundingUnit b * spectralNorm A := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have he := roundedSum_error b hb (traceComplexInputs A).reverse
    (by simpa only [List.length_reverse, traceComplexInputs, List.length_ofFn] using hsmall)
  calc
    _ = |(roundedSum b (traceComplexInputs A).reverse - exactSum (traceComplexInputs A).reverse).re| := by
      rw [Complex.sub_re, trace_inputs_exact, roundedTrace_eq_complex]
    _ ≤ ‖roundedSum b (traceComplexInputs A).reverse - exactSum (traceComplexInputs A).reverse‖ :=
      Complex.abs_re_le_norm _
    _ ≤ 16 * (m : ℝ) * roundingUnit b * sumWeight (traceComplexInputs A).reverse := by
      simpa only [List.length_reverse, traceComplexInputs, List.length_ofFn] using he
    _ ≤ 16 * (m : ℝ) * roundingUnit b * ((m : ℝ) * spectralNorm A) :=
      mul_le_mul_of_nonneg_left (trace_inputs_weight A) (by positivity)
    _ = _ := by ring

theorem trace_kernel_budgets (m : ℕ) (hm : 1 ≤ m) (b : ℕ) (q : ℝ)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q) (hq : q ≤ 1 / 4) :
    (m : ℝ) * roundingUnit b ≤ 1 / 4 ∧ 16 * (m : ℝ)^2 * roundingUnit b ≤ q := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu := (roundingUnit_pos b).le
  have hm6 : (m : ℝ) ≤ (m : ℝ)^6 := by simpa using pow_le_pow_right₀ hmR (by decide : 1 ≤ 6)
  have hm26 : (m : ℝ)^2 ≤ (m : ℝ)^6 := pow_le_pow_right₀ hmR (by decide : 2 ≤ 6)
  have hmC : (m : ℝ) ≤ (2 : ℝ)^20 * (m : ℝ)^6 := by
    have ht := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2^20) (by positivity : 0 ≤ (m : ℝ)^6)
    nlinarith
  have h16C : 16 * (m : ℝ)^2 ≤ (2 : ℝ)^20 * (m : ℝ)^6 := by
    have ht := mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 2^20) (by positivity : 0 ≤ (m : ℝ)^6)
    nlinarith
  exact ⟨(mul_le_mul_of_nonneg_right hmC hu).trans (hkernel.trans hq),
    (mul_le_mul_of_nonneg_right h16C hu).trans hkernel⟩

theorem roundedTrace_error_common_q (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) ℂ) (q : ℝ)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q) (hq : q ≤ 1 / 4) :
    |roundedTrace b A - A.trace.re| ≤ q * spectralNorm A := by
  have ht := trace_kernel_budgets m hm b q hkernel hq
  exact (roundedTrace_error b hb A ht.1).trans
    (mul_le_mul_of_nonneg_right ht.2 (spectralNorm_nonneg A))

theorem trace_real_difference_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    |A.trace.re - B.trace.re| ≤ (m : ℝ) * spectralNorm (A - B) := by
  have ht : |(A - B).trace.re| ≤ (m : ℝ) * spectralNorm (A - B) := by
    calc
      _ ≤ ‖(A - B).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin m, ‖(A - B) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, spectralNorm (A - B) :=
        Finset.sum_le_sum (fun i _ => norm_entry_le_spectralNorm _ i i)
      _ = _ := by simp
  simpa only [Matrix.trace_sub, Complex.sub_re] using ht

end SchurFormal.RoundedSum
