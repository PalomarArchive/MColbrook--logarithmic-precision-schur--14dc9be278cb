module

public import Schur.RandomWordProgram

public section
namespace SchurFormal.RandomWordVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def wordAfter {cap : ℕ} (tape : FairBitTape cap) (start : ℕ)
    (s : MachineState wordProgram) : ℕ → MachineState wordProgram
  | 0 => s
  | k + 1 => wordIteration (wordAfter tape start s k) k (readWord tape start k)
      (2 ^ k) (tapeBit tape (start + k))

theorem wordAfter_ready {cap : ℕ} (tape : FairBitTape cap) (start m : ℕ)
    (s : MachineState wordProgram) (h : WordReady s m 0 0 1) (k : ℕ) :
    WordReady (wordAfter tape start s k) m k (readWord tape start k) (2 ^ k) := by
  induction k with
  | zero => simpa [wordAfter, readWord_zero] using h
  | succ k ih =>
    simpa only [wordAfter, readWord_succ, pow_succ] using
      word_iteration_ready (wordAfter tape start s k) m k
        (readWord tape start k) (2 ^ k) (tapeBit tape (start + k)) ih

theorem wordAfter_used {cap : ℕ} (tape : FairBitTape cap) (start : ℕ)
    (s : MachineState wordProgram) (hs : s.usedBits = start) (k : ℕ) :
    (wordAfter tape start s k).usedBits = start + k := by
  induction k with
  | zero => simpa [wordAfter] using hs
  | succ k ih => simp [wordAfter, wordIteration, ih, Nat.add_assoc]

theorem wordAfter_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (start m : ℕ) (s : MachineState wordProgram)
    (h : WordReady s m 0 0 1) (hs : s.usedBits = start) (hcap : start + m ≤ cap)
    (k : ℕ) (hk : k ≤ m) :
    runFrom wordProgram A tape s (5 * k) = wordAfter tape start s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkm : k < m := by omega
    have htk : start + k < cap := by omega
    have hu := wordAfter_used tape start s hs k
    have hu' : (wordAfter tape start s k).usedBits < cap := by omega
    have hbit : tape ⟨(wordAfter tape start s k).usedBits, hu'⟩ =
        tapeBit tape (start + k) := by
      simp [tapeBit, htk, hu]
    rw [show 5 * (k + 1) = 5 * k + 5 by omega, runFrom_add, ih (by omega)]
    change runFrom wordProgram A tape (wordAfter tape start s k) 5 =
      wordIteration (wordAfter tape start s k) k (readWord tape start k)
        (2 ^ k) (tapeBit tape (start + k))
    simpa only [hbit] using word_iteration_steps A tape (wordAfter tape start s k)
      m k (readWord tape start k) (2 ^ k)
      (wordAfter_ready tape start m s h k) hkm hu'

theorem wordAfter_frame {cap : ℕ} (tape : FairBitTape cap) (start : ℕ)
    (s : MachineState wordProgram) (k : ℕ) :
    (wordAfter tape start s k).reals = s.reals ∧
      (wordAfter tape start s k).memory = s.memory ∧
      (wordAfter tape start s k).precision = s.precision ∧
      (∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 →
        (wordAfter tape start s k).naturals i = s.naturals i) := by
  induction k with
  | zero => simp [wordAfter]
  | succ k ih =>
    rcases ih with ⟨hr, hm, hp, hn⟩
    refine ⟨hr, hm, hp, ?_⟩
    intro i hi4 hi5 hi6
    simp [wordAfter, wordIteration, hi4, hi5, hi6, hn i hi4 hi5 hi6]

end SchurFormal.RandomWordVM
