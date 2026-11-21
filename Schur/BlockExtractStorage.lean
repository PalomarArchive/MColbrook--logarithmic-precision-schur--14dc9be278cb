module
public import Schur.CopyMemory
public section
namespace SchurFormal.FrameStorage
open SchurFormal.Operational CopyVM
set_option backward.isDefEq.respectTransparency false

@[expose] def blockExtractConfig (n m source target start : ℕ) : CopyVM.Config where
  rows := m
  cols := m
  source := source
  target := target
  sourceStride := n
  targetStride := m
  sourceRow := start
  sourceCol := start
  targetRow := 0
  targetCol := 0

theorem blockExtract_targetAddress (n m source target start i j : ℕ) :
    targetAddress (blockExtractConfig n m source target start) i j=
      MultiplyVM.address target m i j := by
  simp [targetAddress,blockExtractConfig]

theorem blockExtract_sourceAddress (n m source target start i j : ℕ) :
    sourceAddress (blockExtractConfig n m source target start) i j=
      MultiplyVM.address source n (start+i) (start+j) := rfl

theorem copyAfter_extracted_block (s : MachineState copyProgram) (n m source target start i j : ℕ)
    (hi : i < m) (hj : j < m) (hsep : Separated (blockExtractConfig n m source target start)) :
    MultiplyVM.memoryComplex (copyAfter s (blockExtractConfig n m source target start)).memory target m i j=
      MultiplyVM.memoryComplex s.memory source n (start+i) (start+j) := by
  have hcols : (blockExtractConfig n m source target start).targetCol+
      (blockExtractConfig n m source target start).cols ≤
        (blockExtractConfig n m source target start).targetStride := by change 0+m ≤ m; omega
  have hmem (e : Fin 2) := copyAfter_target_component s _ hsep hcols i j hi hj e
  apply Complex.ext
  · exact congrArg realValue (by
      simpa only [blockExtract_targetAddress,blockExtract_sourceAddress,Fin.val_zero,Nat.add_zero] using hmem 0)
  · exact congrArg realValue (by
      simpa only [blockExtract_targetAddress,blockExtract_sourceAddress,Fin.val_one] using hmem 1)

theorem copy_program_extracted_block {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (n m source target start i j : ℕ)
    (hInputs : Inputs s (blockExtractConfig n m source target start)) (hpc : s.pc=0)
    (hi : i < m) (hj : j < m) (hsep : Separated (blockExtractConfig n m source target start)) :
    MultiplyVM.memoryComplex (runFrom copyProgram A tape s ((20*m+4)*m+5)).memory target m i j=
      MultiplyVM.memoryComplex s.memory source n (start+i) (start+j) := by
  have hRun := copy_steps A tape s (blockExtractConfig n m source target start) hInputs hpc
  change runFrom copyProgram A tape s ((20*m+4)*m+5)=copyAfter s (blockExtractConfig n m source target start) at hRun
  rw [hRun]
  exact copyAfter_extracted_block s n m source target start i j hi hj hsep
end SchurFormal.FrameStorage
