module
public import Schur.InitialShiftMemoryLoops
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem columns_metadata (b m : ℕ) (horizontal : Bool) (src out j fuel : ℕ)
    (s : MachineState shiftProgram) :
    (columnsAfter b m horizontal src out j fuel s).precision=s.precision ∧
      (columnsAfter b m horizontal src out j fuel s).usedBits=s.usedBits ∧
      (columnsAfter b m horizontal src out j fuel s).reals 0=s.reals 0 ∧
      (columnsAfter b m horizontal src out j fuel s).status=s.status := by
  induction fuel generalizing s j with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ fuel ih =>
    simpa [columnsAfter,entryAfter,Function.update_apply] using
      ih (j+1) (entryAfter s b m horizontal src out (s.naturals 10) j)

theorem rows_metadata (b m : ℕ) (horizontal : Bool) (src out fuel : ℕ)
    (s : MachineState shiftProgram) :
    (rowsAfter b m horizontal src out fuel s).precision=s.precision ∧
      (rowsAfter b m horizontal src out fuel s).usedBits=s.usedBits ∧
      (rowsAfter b m horizontal src out fuel s).reals 0=s.reals 0 ∧
      (rowsAfter b m horizontal src out fuel s).status=s.status := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ fuel ih =>
    let t := columnsAfter b m horizontal src out 0 m {s with pc:=7}
    obtain ⟨hp,hbits,hcut,hs⟩ := ih (rowAdvance t)
    obtain ⟨cp,cbits,ccut,cs⟩ := columns_metadata b m horizontal src out 0 m {s with pc:=7}
    exact ⟨hp.trans cp,hbits.trans cbits,hcut.trans ccut,hs.trans cs⟩

theorem shift_matrix_return {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (b : ℕ) (horizontal : Bool) (src out : ℕ)
    (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hh : s.naturals 4=if horizontal then 1 else 0)
    (hsrc : s.naturals 5=src) (hout : s.naturals 6=out)
    (hC : ∀i j,memoryComplex s.memory src m i.val j.val=C i j)
    (hcut : realValue (s.reals 0)=cut) (hdisjoint : src+2*m*m ≤ out) :
    (runFrom shiftProgram A tape s (19*m*m+4*m+7)).pc=34 ∧
      (runFrom shiftProgram A tape s (19*m*m+4*m+7)).status=.running ∧
      (∀i j,memoryComplex (runFrom shiftProgram A tape s (19*m*m+4*m+7)).memory
        out m i.val j.val=roundedInitialShift b horizontal C cut i j) ∧
      (runFrom shiftProgram A tape s (19*m*m+4*m+7)).precision=s.precision ∧
      (runFrom shiftProgram A tape s (19*m*m+4*m+7)).usedBits=s.usedBits ∧
      (runFrom shiftProgram A tape s (19*m*m+4*m+7)).reals 0=s.reals 0 ∧
      (∀a,a < out ∨ out+2*m*m ≤ a →
        (runFrom shiftProgram A tape s (19*m*m+4*m+7)).memory a=s.memory a) := by
  have hvalue := shift_entry_memory A tape s b horizontal src out C cut hpc hs hp hm hh hsrc hout
    hC hcut hdisjoint
  have hmeta := rows_metadata b m horizontal src out m (initialized s b)
  have hreturn := shift_entry_return A tape s b m horizontal src out hpc hs hp hm hh hsrc hout
  refine ⟨by rw [hreturn],?_,hvalue.1,?_,?_,?_,hvalue.2⟩
  · rw [hreturn]
    exact hmeta.2.2.2.trans hs
  · rw [hreturn]
    exact hmeta.1
  · rw [hreturn]
    exact hmeta.2.1
  · rw [hreturn]
    simpa [initialized,Function.update_apply] using hmeta.2.2.1

#print axioms columns_metadata
#print axioms rows_metadata
#print axioms shift_matrix_return
end SchurFormal.InitialShiftVM
