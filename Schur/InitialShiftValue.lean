module
public import Schur.InitialShiftExecution
public import Schur.InitialShiftMemory
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem rowMajor_injective {m : ℕ} {i j p q : Fin m}
    (h : m*i.val+j.val=m*p.val+q.val) : i=p ∧ j=q := by
  have hi : i.val=p.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
      nlinarith [j.isLt,q.isLt]
    · have hm := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hgt)
      nlinarith [j.isLt,q.isLt]
  exact ⟨Fin.ext hi,Fin.ext (by rw [hi] at h;omega)⟩

theorem rowMajor_lt_square {m : ℕ} (i j : Fin m) : m*i.val+j.val < m*m := by
  have hm := Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.isLt)
  nlinarith [j.isLt]

structure ShiftMemory (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out completed : ℕ) (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (original : ℕ→BinaryFloat) : Prop where
  input : ∀i j,memoryComplex s.memory src m i.val j.val=C i j
  cutValue : realValue (s.reals 0)=cut
  filled : ∀i j,m*i.val+j.val < completed →
    memoryComplex s.memory out m i.val j.val=roundedInitialShift b horizontal C cut i j
  outside : ∀a,a < out ∨ out+2*m*m ≤ a → s.memory a=original a

theorem shift_memory_step (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out : ℕ) (i j : Fin m) (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (original : ℕ→BinaryFloat)
    (h : ShiftMemory s b m horizontal src out (m*i.val+j.val) C cut original)
    (hdisjoint : src+2*m*m ≤ out) :
    ShiftMemory (entryAfter s b m horizontal src out i.val j.val) b m horizontal
      src out (m*i.val+j.val+1) C cut original := by
  have hKeep (a : ℕ) (ha : a < out) :
      (entryAfter s b m horizontal src out i.val j.val).memory a=s.memory a :=
    entryAfter_memory_frame s b m horizontal src out i.val j.val a (by omega) (by omega)
  have hKeepEarlier (a : ℕ) (ha : a < out+2*(i.val*m+j.val)) :
      (entryAfter s b m horizontal src out i.val j.val).memory a=s.memory a :=
    entryAfter_memory_frame s b m horizontal src out i.val j.val a (by omega) (by omega)
  constructor
  · intro p q
    have hflat := rowMajor_lt_square p q
    apply Complex.ext
    · change realValue ((entryAfter s b m horizontal src out i.val j.val).memory
        (address src m p.val q.val))=(C p q).re
      rw [hKeep _ (by unfold address;nlinarith)]
      exact congrArg Complex.re (h.input p q)
    · change realValue ((entryAfter s b m horizontal src out i.val j.val).memory
        (address src m p.val q.val+1))=(C p q).im
      rw [hKeep _ (by unfold address;nlinarith)]
      exact congrArg Complex.im (h.input p q)
  · simpa [entryAfter] using h.cutValue
  · intro p q hpq
    by_cases heq : m*p.val+q.val=m*i.val+j.val
    · obtain ⟨rfl,rfl⟩ := rowMajor_injective heq
      rw [entryAfter_memory_entry,shiftEntry_matrix b horizontal src s.memory (s.reals 0) C h.input]
      rw [h.cutValue]
    · have hlt : m*p.val+q.val < m*i.val+j.val := by omega
      have hRe := hKeepEarlier (address out m p.val q.val) (by unfold address;nlinarith)
      have hIm := hKeepEarlier (address out m p.val q.val+1) (by unfold address;nlinarith)
      apply Complex.ext
      · change realValue ((entryAfter s b m horizontal src out i.val j.val).memory
          (address out m p.val q.val))=(roundedInitialShift b horizontal C cut p q).re
        rw [hRe]
        exact congrArg Complex.re (h.filled p q hlt)
      · change realValue ((entryAfter s b m horizontal src out i.val j.val).memory
          (address out m p.val q.val+1))=(roundedInitialShift b horizontal C cut p q).im
        rw [hIm]
        exact congrArg Complex.im (h.filled p q hlt)
  · intro a ha
    have hflat := rowMajor_lt_square i j
    have hre : a ≠ out+2*(i.val*m+j.val) := by rcases ha with ha | ha <;> nlinarith
    have him : a ≠ out+2*(i.val*m+j.val)+1 := by rcases ha with ha | ha <;> nlinarith
    rw [entryAfter_memory_frame s b m horizontal src out i.val j.val a hre him]
    exact h.outside a ha

#print axioms rowMajor_injective
#print axioms rowMajor_lt_square
#print axioms shift_memory_step
end SchurFormal.InitialShiftVM
