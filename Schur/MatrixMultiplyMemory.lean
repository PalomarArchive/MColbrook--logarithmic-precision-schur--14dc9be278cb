module

public import Schur.MatrixMultiplyRows
public import Schur.MatrixMultiplyStorage

public section

namespace SchurFormal.MultiplyVM

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def productEntry {n : ℕ} (b : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ℂ :=
  roundedDot b (List.ofFn (fun k : Fin n => (X i k, Y k j)))

structure ProductMemory {n : ℕ} (s : MachineState multiplyProgram)
    (b a c out : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) (q : ℕ) : Prop where
  left : ∀ i j, memoryComplex s.memory a n i.val j.val = X i j
  right : ∀ i j, memoryComplex s.memory c n i.val j.val = Y i j
  output : ∀ i j, n * i.val + j.val < q →
    memoryComplex s.memory out n i.val j.val = productEntry b X Y i j

theorem productMemory_of_memory_eq {n b a c out q : ℕ}
    {s t : MachineState multiplyProgram} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hmem : t.memory = s.memory) (h : ProductMemory s b a c out X Y q) :
    ProductMemory t b a c out X Y q := by
  constructor
  · simpa only [hmem] using h.left
  · simpa only [hmem] using h.right
  · simpa only [hmem] using h.output

theorem entryAfter_productMemory {n : ℕ} (b a c out : ℕ)
    (i j : Fin n) (s : MachineState multiplyProgram)
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (h : ProductMemory s b a c out X Y (n * i.val + j.val))
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out) :
    ProductMemory (entryAfter b n a c out i.val j.val s) b a c out X Y
      (n * i.val + j.val + 1) := by
  constructor
  · intro u v
    rw [entryAfter_preserves_input b n a c out i.val j.val a u.val v.val s
      u.isLt v.isLt ha, h.left]
  · intro u v
    rw [entryAfter_preserves_input b n a c out i.val j.val c u.val v.val s
      u.isLt v.isLt hc, h.right]
  · intro u v huv
    by_cases hlt : n * u.val + v.val < n * i.val + j.val
    · have hne : (u.val, v.val) ≠ (i.val, j.val) := by
        intro heq
        have he := congrArg (fun p : ℕ × ℕ => n * p.1 + p.2) heq
        dsimp at he
        omega
      rw [entryAfter_preserves_other_output b n a c out i.val j.val u.val v.val s
        j.isLt v.isLt hne]
      exact h.output u v hlt
    · have heq : n * u.val + v.val = n * i.val + j.val := by omega
      obtain ⟨hui, hvj⟩ := flatIndex_injective v.isLt j.isLt heq
      have hu : u = i := Fin.ext hui
      have hv : v = j := Fin.ext hvj
      subst u
      subst v
      rw [entryAfter_value]
      unfold productEntry
      congr 1
      apply congrArg List.ofFn
      funext k
      rw [h.left i k, h.right k j]

theorem columnsAfter_productMemory {n : ℕ} (b a c out i j k : ℕ)
    (s : MachineState multiplyProgram) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hi : i < n) (hk : j + k ≤ n)
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (h : ProductMemory s b a c out X Y (n * i + j)) :
    ProductMemory (columnsAfter b n a c out i j s k) b a c out X Y
      (n * i + (j + k)) := by
  induction k generalizing j s with
  | zero => simpa [columnsAfter] using h
  | succ k ih =>
    have hj : j < n := by omega
    have hstep := entryAfter_productMemory b a c out ⟨i, hi⟩ ⟨j, hj⟩ s X Y h ha hc
    have hstep' : ProductMemory (entryAfter b n a c out i j s) b a c out X Y
        (n * i + (j + 1)) := by
      simpa [Nat.add_assoc] using hstep
    simpa [columnsAfter, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (j + 1) (entryAfter b n a c out i j s) (by omega) hstep'

theorem rowAfter_productMemory {n : ℕ} (b a c out i : ℕ)
    (s : MachineState multiplyProgram) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hi : i < n) (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (h : ProductMemory s b a c out X Y (n * i)) :
    ProductMemory (rowAfter b n a c out i s) b a c out X Y (n * (i + 1)) := by
  have hstart : ProductMemory (startRowState s) b a c out X Y (n * i + 0) := by
    apply productMemory_of_memory_eq (s := s) (t := startRowState s) rfl
    simpa using h
  have hcols := columnsAfter_productMemory b a c out i 0 n (startRowState s) X Y
    hi (by omega) ha hc hstart
  have hcount : n * i + (0 + n) = n * (i + 1) := by ring
  rw [hcount] at hcols
  exact productMemory_of_memory_eq
    (s := columnsAfter b n a c out i 0 (startRowState s) n)
    (t := rowAfter b n a c out i s) rfl hcols

theorem rowsAfter_productMemory {n : ℕ} (b a c out i k : ℕ)
    (s : MachineState multiplyProgram) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hk : i + k ≤ n) (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (h : ProductMemory s b a c out X Y (n * i)) :
    ProductMemory (rowsAfter b n a c out i s k) b a c out X Y (n * (i + k)) := by
  induction k generalizing i s with
  | zero => simpa [rowsAfter] using h
  | succ k ih =>
    have hi : i < n := by omega
    have hstep := rowAfter_productMemory b a c out i s X Y hi ha hc h
    simpa [rowsAfter, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (i + 1) (rowAfter b n a c out i s) (by omega) hstep

theorem matrixAfter_productMemory {n : ℕ} (b a c out : ℕ)
    (s : MachineState multiplyProgram) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (hleft : ∀ i j : Fin n, memoryComplex s.memory a n i.val j.val = X i j)
    (hright : ∀ i j : Fin n, memoryComplex s.memory c n i.val j.val = Y i j) :
    ProductMemory (matrixAfter b n a c out s) b a c out X Y (n * n) := by
  have hstart : ProductMemory (initializeMatrixState s) b a c out X Y (n * 0) := by
    constructor
    · exact hleft
    · exact hright
    · intro i j hij
      omega
  have hrows := rowsAfter_productMemory b a c out 0 n (initializeMatrixState s) X Y
    (by omega) ha hc hstart
  apply productMemory_of_memory_eq
    (s := rowsAfter b n a c out 0 (initializeMatrixState s) n)
    (t := matrixAfter b n a c out s) rfl
  simpa using hrows

theorem matrixAfter_value {n : ℕ} (b a c out : ℕ)
    (s : MachineState multiplyProgram) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a + 2 * n * n ≤ out) (hc : c + 2 * n * n ≤ out)
    (hleft : ∀ i j : Fin n, memoryComplex s.memory a n i.val j.val = X i j)
    (hright : ∀ i j : Fin n, memoryComplex s.memory c n i.val j.val = Y i j)
    (i j : Fin n) :
    memoryComplex (matrixAfter b n a c out s).memory out n i.val j.val =
      productEntry b X Y i j :=
  (matrixAfter_productMemory b a c out s X Y ha hc hleft hright).output i j
    (flatIndex_lt i.isLt j.isLt)

end SchurFormal.MultiplyVM
