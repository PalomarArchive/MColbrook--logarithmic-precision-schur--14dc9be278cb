module
public import Schur.InitialShiftProgram
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem shiftEntry_matrix (b : ℕ) {m : ℕ} (horizontal : Bool) (src : ℕ)
    (memory : ℕ→BinaryFloat) (cut : BinaryFloat) (C : Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀i j,memoryComplex memory src m i.val j.val=C i j) (i j : Fin m) :
    (⟨realValue (shiftEntry b m horizontal src i.val j.val memory cut).1,
      realValue (shiftEntry b m horizontal src i.val j.val memory cut).2⟩ : ℂ)=
      roundedInitialShift b horizontal C (realValue cut) i j := by
  have hre : realValue (memory (src+2*(m*i.val+j.val)))=(C i j).re := by
    simpa [memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      using congrArg Complex.re (hC i j)
  have him : realValue (memory (src+2*(m*i.val+j.val)+1))=(C i j).im := by
    simpa [memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      using congrArg Complex.im (hC i j)
  simp only [Nat.mul_comm] at hre him
  have hval : (i.val=j.val) ↔ i=j := Fin.ext_iff.symm
  cases horizontal <;> by_cases hij : i=j
  all_goals apply Complex.ext
  all_goals simp_all [shiftEntry,Nat.mul_comm,roundedInitialShift,shiftOrientation,
    roundedMatrixAdd,roundMatrix,roundComplex,Matrix.one_apply,sub_eq_add_neg,
    Complex.mul_re,Complex.mul_im]

theorem entryAfter_memory_entry (s : MachineState shiftProgram) (b m : ℕ)
    (horizontal : Bool) (src out i j : ℕ) :
    memoryComplex (entryAfter s b m horizontal src out i j).memory out m i j=
      ⟨realValue (shiftEntry b m horizontal src i j s.memory (s.reals 0)).1,
        realValue (shiftEntry b m horizontal src i j s.memory (s.reals 0)).2⟩ := by
  apply Complex.ext
  all_goals simp [entryAfter,memoryComplex,address,Function.update_apply,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem entryAfter_memory_frame (s : MachineState shiftProgram) (b m : ℕ)
    (horizontal : Bool) (src out i j a : ℕ)
    (hre : a ≠ out+2*(i*m+j)) (him : a ≠ out+2*(i*m+j)+1) :
    (entryAfter s b m horizontal src out i j).memory a=s.memory a := by
  simp [entryAfter,Function.update_apply,hre,him]

#print axioms shiftEntry_matrix
#print axioms entryAfter_memory_entry
#print axioms entryAfter_memory_frame
end SchurFormal.InitialShiftVM
