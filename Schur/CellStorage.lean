module
public import Schur.CopyMemory
public import Schur.CopyIntervals
public import Schur.CopyOutside
public import Schur.CellSubdivision
public section
namespace SchurFormal.CellStorage
open SchurFormal.Operational CopyVM CellSubdivision
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def storedCell (memory : ℕ→BinaryFloat) (base leader : ℕ) : Cell :=
  ⟨realValue (memory (base+4*leader)),realValue (memory (base+4*leader+1)),
    realValue (memory (base+4*leader+2)),realValue (memory (base+4*leader+3))⟩

@[expose] def cellCopyConfig (base source target : ℕ) : CopyVM.Config where
  rows := 1
  cols := 2
  source := base+4*source
  target := base+4*target
  sourceStride := 2
  targetStride := 2
  sourceRow := 0
  sourceCol := 0
  targetRow := 0
  targetCol := 0

theorem cellCopy_separated (base source target : ℕ) (hne : source≠target) :
    Separated (cellCopyConfig base source target) := by
  apply separated_of_disjoint_intervals _ (by decide : 0+2 ≤ 2) (by decide : 0+2 ≤ 2)
  change base+4*source+2*(0+1)*2 ≤ base+4*target ∨
    base+4*target+2*(0+1)*2 ≤ base+4*source
  omega

theorem copyAfter_storedCell (s : MachineState copyProgram) (base source target : ℕ)
    (hne : source≠target) :
    storedCell (copyAfter s (cellCopyConfig base source target)).memory base target=
      storedCell s.memory base source := by
  have hsep := cellCopy_separated base source target hne
  have htarget : (cellCopyConfig base source target).targetCol+
      (cellCopyConfig base source target).cols ≤ (cellCopyConfig base source target).targetStride := by change 0+2 ≤ 2; decide
  have h0 := copyAfter_target_component s _ hsep htarget 0 0 (by change 0<1; decide) (by change 0<2; decide) 0
  have h1 := copyAfter_target_component s _ hsep htarget 0 0 (by change 0<1; decide) (by change 0<2; decide) 1
  have h2 := copyAfter_target_component s _ hsep htarget 0 1 (by change 0<1; decide) (by change 1<2; decide) 0
  have h3 := copyAfter_target_component s _ hsep htarget 0 1 (by change 0<1; decide) (by change 1<2; decide) 1
  unfold storedCell
  congr 1
  all_goals apply congrArg realValue
  · simpa [targetAddress,sourceAddress,cellCopyConfig,MultiplyVM.address] using h0
  · simpa [targetAddress,sourceAddress,cellCopyConfig,MultiplyVM.address,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h1
  · simpa [targetAddress,sourceAddress,cellCopyConfig,MultiplyVM.address,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h2
  · convert h3 using 1 <;> congr 1 <;>
      simp only [targetAddress,sourceAddress,cellCopyConfig,MultiplyVM.address,Fin.val_one] <;> omega

theorem copyAfter_storedCell_other (s : MachineState copyProgram) (base source target leader : ℕ)
    (hne : leader≠target) :
    storedCell (copyAfter s (cellCopyConfig base source target)).memory base leader=
      storedCell s.memory base leader := by
  have hmem (e : Fin 4) :
      (copyAfter s (cellCopyConfig base source target)).memory (base+4*leader+e.val)=
        s.memory (base+4*leader+e.val) := by
    apply copyAfter_memory_outside_all
    intro u hu v hv f
    change u<1 at hu
    change v<2 at hv
    have he:=e.isLt
    have hf:=f.isLt
    simp only [targetAddress,cellCopyConfig,MultiplyVM.address]
    omega
  unfold storedCell
  congr 1
  · exact congrArg realValue (by simpa using hmem 0)
  · exact congrArg realValue (by simpa using hmem 1)
  · exact congrArg realValue (by simpa using hmem 2)
  · exact congrArg realValue (by simpa using hmem 3)

theorem copy_program_storedCell {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (base source target : ℕ)
    (h : Inputs s (cellCopyConfig base source target)) (hpc : s.pc=0)
    (hne : source≠target) :
    storedCell (runFrom copyProgram A tape s 49).memory base target=storedCell s.memory base source := by
  have hRun := copy_steps A tape s (cellCopyConfig base source target) h hpc
  change runFrom copyProgram A tape s 49=copyAfter s (cellCopyConfig base source target) at hRun
  rw [hRun]
  exact copyAfter_storedCell s base source target hne
end SchurFormal.CellStorage
