module

public import Schur.MatrixMultiplyLoops

public section

namespace SchurFormal.MultiplyVM

set_option backward.isDefEq.respectTransparency false

theorem flatIndex_lt {n i j : ℕ} (hi : i < n) (hj : j < n) :
    n * i + j < n * n := by
  have h := Nat.mul_le_mul_left n (show i + 1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem address_bounds {base n i j : ℕ} (hi : i < n) (hj : j < n) :
    base ≤ address base n i j ∧ address base n i j + 1 < base + 2 * n * n := by
  have h := flatIndex_lt hi hj
  have hcount : 2 * n * n = (n * n) * 2 := by ring
  rw [hcount]
  dsimp [address]
  constructor <;> omega

theorem flatIndex_injective {n i j i' j' : ℕ} (hj : j < n) (hj' : j' < n)
    (heq : n * i + j = n * i' + j') : i = i' ∧ j = j' := by
  have hn : 0 < n := by omega
  have hmod := congrArg (fun k => k % n) heq
  have hjj : j = j' := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt hj'] using hmod
  have hmul : n * i = n * i' := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hn hmul, hjj⟩

theorem address_component_injective {base n i j i' j' e e' : ℕ}
    (hj : j < n) (hj' : j' < n) (he : e < 2) (he' : e' < 2)
    (heq : address base n i j + e = address base n i' j' + e') :
    i = i' ∧ j = j' ∧ e = e' := by
  have hflat : n * i + j = n * i' + j' := by dsimp [address] at heq; omega
  obtain ⟨hii, hjj⟩ := flatIndex_injective hj hj' hflat
  subst i'
  subst j'
  exact ⟨rfl, rfl, by omega⟩

theorem entryAfter_memoryComplex_outside (b n a c out i j base u v : ℕ)
    (s : MachineState multiplyProgram)
    (h00 : address base n u v ≠ address out n i j)
    (h01 : address base n u v ≠ address out n i j + 1)
    (h10 : address base n u v + 1 ≠ address out n i j)
    (h11 : address base n u v + 1 ≠ address out n i j + 1) :
    memoryComplex (entryAfter b n a c out i j s).memory base n u v =
      memoryComplex s.memory base n u v := by
  apply Complex.ext <;>
    simp only [memoryComplex, entryAfter_memory_outside b n a c out i j _ s h00 h01,
      entryAfter_memory_outside b n a c out i j _ s h10 h11]

theorem entryAfter_preserves_input (b n a c out i j base u v : ℕ)
    (s : MachineState multiplyProgram) (hu : u < n) (hv : v < n)
    (hbase : base + 2 * n * n ≤ out) :
    memoryComplex (entryAfter b n a c out i j s).memory base n u v =
      memoryComplex s.memory base n u v := by
  obtain ⟨hlo, hhi⟩ := address_bounds (base := base) hu hv
  have hout : out ≤ address out n i j := by simp [address]
  apply entryAfter_memoryComplex_outside <;> omega

theorem entryAfter_preserves_other_output (b n a c out i j u v : ℕ)
    (s : MachineState multiplyProgram) (hj : j < n) (hv : v < n)
    (hne : (u, v) ≠ (i, j)) :
    memoryComplex (entryAfter b n a c out i j s).memory out n u v =
      memoryComplex s.memory out n u v := by
  have hsep (e e' : ℕ) (he : e < 2) (he' : e' < 2)
      (heq : address out n u v + e = address out n i j + e') : False := by
    obtain ⟨hui, hvj, _⟩ := address_component_injective hv hj he he' heq
    exact hne (by simp [hui, hvj])
  apply entryAfter_memoryComplex_outside
  · intro heq
    exact hsep 0 0 (by omega) (by omega) (by simpa using heq)
  · intro heq
    exact hsep 0 1 (by omega) (by omega) (by simpa using heq)
  · intro heq
    exact hsep 1 0 (by omega) (by omega) (by simpa using heq)
  · intro heq
    exact hsep 1 1 (by omega) (by omega) heq

end SchurFormal.MultiplyVM
