module
public import Schur.InitialShiftValue
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem columns_memory (b m : ℕ) (horizontal : Bool) (src out i j fuel : ℕ)
    (s : MachineState shiftProgram) (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (original : ℕ→BinaryFloat) (hready : ShiftReady s b m horizontal src out i j)
    (hi : i < m) (hfit : j+fuel ≤ m)
    (hmem : ShiftMemory s b m horizontal src out (m*i+j) C cut original)
    (hdisjoint : src+2*m*m ≤ out) :
    ShiftMemory (columnsAfter b m horizontal src out j fuel s) b m horizontal src out
      (m*i+(j+fuel)) C cut original := by
  induction fuel generalizing s j with
  | zero => simpa only [columnsAfter,Nat.add_zero] using hmem
  | succ fuel ih =>
    have hj : j < m := by omega
    have hstep := shift_memory_step s b m horizontal src out ⟨i,hi⟩ ⟨j,hj⟩ C cut original hmem hdisjoint
    have hnext : ShiftMemory (entryAfter s b m horizontal src out i j) b m horizontal
        src out (m*i+(j+1)) C cut original := by simpa only [Nat.add_assoc] using hstep
    have hnextReady := entryAfter_ready s b m horizontal src out i j hready
    have htail := ih (j+1) (entryAfter s b m horizontal src out i j) hnextReady (by omega) hnext
    simpa only [columnsAfter,hready.row,show j+1+fuel=j+(fuel+1) by omega] using htail

theorem rows_memory (b m : ℕ) (horizontal : Bool) (src out i fuel : ℕ)
    (s : MachineState shiftProgram) (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (original : ℕ→BinaryFloat) (hready : RowReady s b m horizontal src out i)
    (hfit : i+fuel ≤ m)
    (hmem : ShiftMemory s b m horizontal src out (m*i) C cut original)
    (hdisjoint : src+2*m*m ≤ out) :
    ShiftMemory (rowsAfter b m horizontal src out fuel s) b m horizontal src out
      (m*(i+fuel)) C cut original := by
  induction fuel generalizing s i with
  | zero => simpa only [rowsAfter,Nat.add_zero] using hmem
  | succ fuel ih =>
    have hi : i < m := by omega
    have hstart : ShiftMemory {s with pc:=7} b m horizontal src out (m*i+0) C cut original :=
      ⟨hmem.input,hmem.cutValue,by simpa only [Nat.add_zero] using hmem.filled,hmem.outside⟩
    have hcols := columns_memory b m horizontal src out i 0 m {s with pc:=7} C cut original
      hready.2 hi (by omega) hstart hdisjoint
    let t := columnsAfter b m horizontal src out 0 m {s with pc:=7}
    have hreadyCols : ShiftReady t b m horizontal src out i m := by
      simpa only [Nat.zero_add] using (columns_steps (0:Matrix (Fin 0) (Fin 0) ℂ)
        (fun q:Fin 0=>Fin.elim0 q) b m horizontal src out i 0 m {s with pc:=7}
        hready.2 (by omega)).2
    have hnextReady := rowAdvance_ready t b m horizontal src out i hreadyCols
    have hnext : ShiftMemory (rowAdvance t) b m horizontal src out (m*(i+1)) C cut original := by
      constructor
      · exact hcols.input
      · exact hcols.cutValue
      · intro p q hpq
        apply hcols.filled p q
        nlinarith
      · exact hcols.outside
    have htail := ih (i+1) (rowAdvance t) hnextReady (by omega) hnext
    simpa only [rowsAfter,show i+1+fuel=i+(fuel+1) by omega] using htail

theorem shift_entry_memory {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b : ℕ) (horizontal : Bool) (src out : ℕ)
    (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hh : s.naturals 4=if horizontal then 1 else 0)
    (hsrc : s.naturals 5=src) (hout : s.naturals 6=out)
    (hC : ∀i j,memoryComplex s.memory src m i.val j.val=C i j)
    (hcut : realValue (s.reals 0)=cut) (hdisjoint : src+2*m*m ≤ out) :
    (∀i j,memoryComplex (runFrom shiftProgram A tape s (19*m*m+4*m+7)).memory
      out m i.val j.val=roundedInitialShift b horizontal C cut i j) ∧
    (∀a,a < out ∨ out+2*m*m ≤ a →
      (runFrom shiftProgram A tape s (19*m*m+4*m+7)).memory a=s.memory a) := by
  have hready := initialized_ready s b m horizontal src out hs hp hm hh hsrc hout
  have hmem : ShiftMemory (initialized s b) b m horizontal src out (m*0) C cut s.memory := by
    constructor
    · exact hC
    · simpa [initialized,Function.update_apply] using hcut
    · intro i j hij
      simp at hij
    · intro a ha;rfl
  have hrows := rows_memory b m horizontal src out 0 m (initialized s b) C cut s.memory
    hready (by omega) hmem hdisjoint
  rw [shift_entry_return A tape s b m horizontal src out hpc hs hp hm hh hsrc hout]
  refine ⟨?_,hrows.outside⟩
  intro i j
  exact hrows.filled i j (by simpa only [Nat.zero_add] using rowMajor_lt_square i j)

#print axioms columns_memory
#print axioms rows_memory
#print axioms shift_entry_memory
end SchurFormal.InitialShiftVM
