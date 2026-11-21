module

public import Schur.SamplerTaylorLoop
public import Schur.SamplerTrigKernel
public import Mathlib.Tactic

/-! Exact value refinement of the finite Taylor loop to the proved
cached recurrence, including the rounded negation of its stored quotient. -/

public section
namespace SchurFormal.SamplerTaylorVM

open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem taylor_coefficient_exact (b : ℕ) (hb : 2 ≤ b) (J offset j : ℕ)
    (ho : offset ≤ 1) (hj : j + 1 < J)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    realValue (roundBits b ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ)) =
      ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ) := by
  exact samplerSeriesProduct_exact b hb J (2 * j + offset + 1) (2 * j + offset + 1 + 1)
    hscaled (by omega) (by omega)

theorem taylor_iteration_values (s : MachineState taylorProgram) (b : ℕ) (hb : 2 ≤ b)
    (offset j : ℕ)
    (hcoeff : realValue (roundBits b ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ)) =
      ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ)) :
    realValue ((taylorIteration s b offset j).reals 0) =
      -samplerRoundedMulDiv b (realValue (s.reals 0)) (realValue (s.reals 1))
        ((((2 * j + offset + 1) * (2 * j + offset + 2) : ℕ)) : ℝ) ∧
      realValue ((taylorIteration s b offset j).reals 1) = realValue (s.reals 1) ∧
      realValue ((taylorIteration s b offset j).reals 2) =
        qrRoundReal b (realValue (s.reals 2) -
          samplerRoundedMulDiv b (realValue (s.reals 0)) (realValue (s.reals 1))
            ((((2 * j + offset + 1) * (2 * j + offset + 2) : ℕ)) : ℝ)) := by
  have hd : 2 * j + offset + 1 + 1 = 2 * j + offset + 2 := by omega
  rw [hd] at hcoeff
  push_cast at hcoeff
  simp [taylorIteration, taylorProgram, samplerRoundedMulDiv, qrRoundReal, hd,
    hcoeff, zero_sub, roundBits_neg_rounded b hb, sub_eq_add_neg]

theorem taylor_after_values (s : MachineState taylorProgram) (b : ℕ) (hb : 2 ≤ b)
    (J K offset : ℕ) (hK : K + 1 ≤ J) (ho : offset ≤ 1) (x : ℝ)
    (hP : realValue (s.reals 0) = x ^ offset / ((offset.factorial : ℕ) : ℝ))
    (hR : realValue (s.reals 1) = qrRoundReal b (x ^ 2))
    (hS : realValue (s.reals 2) = x ^ offset / ((offset.factorial : ℕ) : ℝ))
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60)
    (k : ℕ) (hk : k ≤ K) :
    realValue ((taylorAfter b offset 0 s k).reals 0) = (samplerTaylorStates b x offset k).1 ∧
      realValue ((taylorAfter b offset 0 s k).reals 1) = qrRoundReal b (x ^ 2) ∧
      realValue ((taylorAfter b offset 0 s k).reals 2) = (samplerTaylorStates b x offset k).2 := by
  revert hk
  induction k with
  | zero => intro hk; simp [taylorAfter, samplerTaylorStates, hP, hR, hS]
  | succ k ih =>
    intro hk
    obtain ⟨hp, hr, hs⟩ := ih (by omega)
    have h := taylor_iteration_values (taylorAfter b offset 0 s k) b hb offset k
      (taylor_coefficient_exact b hb J offset k ho (by omega) hscaled)
    simpa only [taylorAfter, Nat.zero_add, samplerTaylorStates, hp, hr, hs,
      sub_eq_add_neg] using h

theorem taylor_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b : ℕ) (hb : 2 ≤ b) (J offset : ℕ)
    (hJpos : 1 ≤ J) (ho : offset ≤ 1) (x : ℝ) (hpc : s.pc = 0) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J - 1) (hoffset : s.naturals 7 = offset)
    (hP : realValue (s.reals 0) = x ^ offset / ((offset.factorial : ℕ) : ℝ))
    (hR : realValue (s.reals 1) = qrRoundReal b (x ^ 2))
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    realValue ((runFrom taylorProgram A tape s (12 * (J - 1) + 6)).reals 2) =
      samplerRoundedTrig b J x offset := by
  rw [taylor_return_from_entry A tape s b hb (J - 1) offset hpc hs hp hJ hoffset]
  have hP' : realValue ((taylorInitialize s b).reals 0) = x ^ offset / ((offset.factorial : ℕ) : ℝ) := by
    simpa [taylorInitialize, taylorProgram] using hP
  have hR' : realValue ((taylorInitialize s b).reals 1) = qrRoundReal b (x ^ 2) := by
    simpa [taylorInitialize, taylorProgram] using hR
  have hS' : realValue ((taylorInitialize s b).reals 2) = x ^ offset / ((offset.factorial : ℕ) : ℝ) := by
    simpa [taylorInitialize, taylorProgram] using hP
  have hv := (taylor_after_values (taylorInitialize s b) b hb J (J - 1) offset
    (by omega) ho x hP' hR' hS' hscaled (J - 1) le_rfl).2.2
  simpa only [taylorReturn, samplerRoundedTrig, ite_eq_right (show J ≠ 0 by omega)] using hv

end SchurFormal.SamplerTaylorVM
