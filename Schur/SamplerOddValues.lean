module

public import Schur.SamplerOddLoop
public import Mathlib.Tactic

/-! Value refinement of the executed odd-series loop to the proved
rounded cached recurrence. Integer coefficient exactness is derived. -/

public section
namespace SchurFormal.SamplerOddVM

open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def oddNegative (mode j : ℕ) : Bool := decide ((j % 2) * mode ≠ 0)

theorem odd_coefficient_exact (b : ℕ) (hb : 2 ≤ b) (J j : ℕ) (hj : j < J)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    realValue (roundBits b ((2 * j + 1 : ℕ) : ℝ)) = ((2 * j + 1 : ℕ) : ℝ) := by
  simpa only [Nat.mul_one] using
    samplerSeriesProduct_exact b hb J (2 * j + 1) 1 hscaled (by omega) (by omega)

theorem odd_iteration_values (s : MachineState oddProgram) (b mode j : ℕ)
    (hcoeff : realValue (roundBits b ((2 * j + 1 : ℕ) : ℝ)) = ((2 * j + 1 : ℕ) : ℝ)) :
    realValue ((oddIteration s b mode j).reals 0) =
      qrRoundReal b (realValue (s.reals 0) * realValue (s.reals 1)) ∧
      realValue ((oddIteration s b mode j).reals 1) = realValue (s.reals 1) ∧
      realValue ((oddIteration s b mode j).reals 2) =
        qrRoundReal b (realValue (s.reals 2) + samplerSigned (oddNegative mode j)
          (qrRoundReal b (realValue (s.reals 0) / ((2 * j + 1 : ℕ) : ℝ)))) := by
  push_cast at hcoeff
  by_cases hp : (j % 2) * mode = 0
  all_goals simp [oddIteration, oddProgram, qrRoundReal, oddNegative, samplerSigned,
    hcoeff, hp, sub_eq_add_neg]

theorem odd_after_values (s : MachineState oddProgram) (b : ℕ) (hb : 2 ≤ b)
    (J mode : ℕ) (w ratio : ℝ)
    (hP : realValue (s.reals 0) = w) (hR : realValue (s.reals 1) = ratio)
    (hS : realValue (s.reals 2) = 0)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60)
    (k : ℕ) (hk : k ≤ J) :
    realValue ((oddAfter b mode 0 s k).reals 0) = (samplerOddStates b w ratio (oddNegative mode) k).1 ∧
      realValue ((oddAfter b mode 0 s k).reals 1) = ratio ∧
      realValue ((oddAfter b mode 0 s k).reals 2) = (samplerOddStates b w ratio (oddNegative mode) k).2 := by
  revert hk
  induction k with
  | zero =>
    intro hk
    simp [oddAfter, samplerOddStates, hP, hR, hS]
  | succ k ih =>
    intro hk
    obtain ⟨hp, hr, hs⟩ := ih (by omega)
    have h := odd_iteration_values (oddAfter b mode 0 s k) b mode k
      (odd_coefficient_exact b hb J k (by omega) hscaled)
    simpa only [oddAfter, Nat.zero_add, samplerOddStates, hp, hr, hs] using h

theorem odd_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b : ℕ) (hb : 2 ≤ b) (J mode : ℕ)
    (w ratio : ℝ) (hpc : s.pc = 0) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J) (hmode : s.naturals 9 = mode)
    (hP : realValue (s.reals 0) = w) (hR : realValue (s.reals 1) = ratio)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    realValue ((runFrom oddProgram A tape s (11 * J + 6)).reals 2) =
      (samplerOddStates b w ratio (oddNegative mode) J).2 := by
  rw [odd_return_from_entry A tape s b hb J mode hpc hs hp hJ hmode]
  have hP' : realValue ((oddInitialize s b).reals 0) = w := by
    simpa [oddInitialize, oddProgram] using hP
  have hR' : realValue ((oddInitialize s b).reals 1) = ratio := by
    simpa [oddInitialize, oddProgram] using hR
  have hS' : realValue ((oddInitialize s b).reals 2) = 0 := by
    simp [oddInitialize, oddProgram, roundBits, floatZero, realValue]
  exact (odd_after_values (oddInitialize s b) b hb J mode w ratio hP' hR' hS' hscaled J le_rfl).2.2

theorem oddNegative_zero (j : ℕ) : oddNegative 0 j = false := by simp [oddNegative]

theorem oddNegative_one (j : ℕ) : oddNegative 1 j = decide (Odd j) := by
  have heq : ((j % 2) * 1 ≠ 0) ↔ Odd j := by
    rw [Nat.mul_one]
    constructor
    · intro hn
      rcases Nat.even_or_odd j with he | ho
      · obtain ⟨k, hk⟩ := he
        omega
      · exact ho
    · intro ho
      obtain ⟨k, hk⟩ := ho
      omega
  unfold oddNegative
  simp only [heq]

end SchurFormal.SamplerOddVM
