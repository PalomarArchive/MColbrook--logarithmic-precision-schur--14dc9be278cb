module

public import Schur.SamplerWordEntry
public import Schur.SelectorProgram

/-! The existing integer selector computes the exact binade of a nonzero
uniform word. No rounded real is converted to a natural number. -/

public section
namespace SchurFormal.SamplerBinadeVM
open SchurFormal.Operational SchurFormal.SelectorVM
set_option autoImplicit false

theorem binade_comparisons (j : ℕ) (hj : 0 < j) :
    (∀ i < Nat.log2 j, 2 * 2 ^ i < j + 1) ∧
      j + 1 ≤ 2 * 2 ^ Nat.log2 j := by
  obtain ⟨hlo, hhi⟩ := samplerWord_binade j hj
  constructor
  · intro i hi
    have hp : 2 ^ (i + 1) ≤ 2 ^ Nat.log2 j :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    rw [pow_succ, Nat.mul_comm] at hp
    omega
  · rw [pow_succ, Nat.mul_comm] at hhi
    omega

theorem binade_selector_returns {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (j : ℕ) (hj : 0 < j) (s : MachineState selectorProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hu : s.naturals 0 = j + 1) (hv : s.naturals 3 = 2)
    (hbase : s.naturals 4 = 2) :
    let final := runFrom selectorProgram A tape s (4 * Nat.log2 j + 5)
    final.status = .running ∧ final.pc = 9 ∧ final.naturals 5 = Nat.log2 j := by
  obtain ⟨hbefore, hterminal⟩ := binade_comparisons j hj
  dsimp only
  rw [selector_return_steps A tape (j + 1) 2 2 (Nat.log2 j) s
    hpc hs hu hv hbase hbefore hterminal]
  exact ⟨selectorAfter_status _ _ _ _ s hs hu hv hbase, rfl,
    selectorAfter_index _ _ _ _ s hs hu hv hbase⟩

theorem binade_selector_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (j : ℕ) (hj : 0 < j) (s : MachineState selectorProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hu : s.naturals 0 = j + 1) (hv : s.naturals 3 = 2)
    (hbase : s.naturals 4 = 2) :
    ∀ i < 4 * Nat.log2 j + 5, (runFrom selectorProgram A tape s i).pc ≠ 9 := by
  obtain ⟨hbefore, hterminal⟩ := binade_comparisons j hj
  exact selector_prefix_active A tape (j + 1) 2 2 (Nat.log2 j) s
    hpc hs hu hv hbase hbefore hterminal

theorem binade_selector_step_bound (j m : ℕ) (hj : 0 < j) (hjm : j < 2 ^ m) :
    4 * Nat.log2 j + 5 ≤ 4 * m + 1 := by
  have hk : Nat.log2 j < m := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_lt_iff_lt_pow (by norm_num : 1 < (2 : ℕ)) hj.ne').mpr hjm
  omega

end SchurFormal.SamplerBinadeVM
