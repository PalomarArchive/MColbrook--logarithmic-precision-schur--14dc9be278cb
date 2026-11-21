module
public import Schur.CopyOutside
public import Schur.CopyIntervals
public section
namespace SchurFormal.FrameStorage
open SchurFormal.Operational CopyVM
set_option backward.isDefEq.respectTransparency false

@[expose] def frameCopyConfig (n m source target start : ℕ) : CopyVM.Config where
  rows := m
  cols := m
  source := source
  target := target
  sourceStride := m
  targetStride := n
  sourceRow := 0
  sourceCol := 0
  targetRow := start
  targetCol := start

theorem frameCopy_targetAddress (n m source target start i j : ℕ) :
    targetAddress (frameCopyConfig n m source target start) i j=
      MultiplyVM.address target n (start+i) (start+j) := rfl

theorem frameCopy_sourceAddress (n m source target start i j : ℕ) :
    sourceAddress (frameCopyConfig n m source target start) i j=
      MultiplyVM.address source m i j := by
  simp [sourceAddress,frameCopyConfig]

theorem copyAfter_frame_block (s : MachineState copyProgram) (n m source target start u v : ℕ)
    (hbound : start+m ≤ n) (hu : u < n) (hv : v < n)
    (hsep : Separated (frameCopyConfig n m source target start)) :
    MultiplyVM.memoryComplex (copyAfter s (frameCopyConfig n m source target start)).memory target n u v=
      if h : start ≤ u ∧ u < start+m ∧ start ≤ v ∧ v < start+m then
        MultiplyVM.memoryComplex s.memory source m (u-start) (v-start)
      else MultiplyVM.memoryComplex s.memory target n u v := by
  by_cases hin : start ≤ u ∧ u < start+m ∧ start ≤ v ∧ v < start+m
  · rw [dite_eq_left hin]
    have hcols : (frameCopyConfig n m source target start).targetCol+
        (frameCopyConfig n m source target start).cols ≤
          (frameCopyConfig n m source target start).targetStride := hbound
    have hmem (e : Fin 2) :=
      copyAfter_target_component s _ hsep hcols (u-start) (v-start)
        (by change u-start<m; omega) (by change v-start<m; omega) e
    have htarget : targetAddress (frameCopyConfig n m source target start) (u-start) (v-start)=
        MultiplyVM.address target n u v := by
      rw [frameCopy_targetAddress]
      congr 1 <;> omega
    apply Complex.ext
    · exact congrArg realValue (by simpa only [htarget,frameCopy_sourceAddress,Fin.val_zero,Nat.add_zero] using hmem 0)
    · exact congrArg realValue (by simpa only [htarget,frameCopy_sourceAddress,Fin.val_one] using hmem 1)
  · rw [dite_eq_right hin]
    have hmem (e : Fin 2) :
        (copyAfter s (frameCopyConfig n m source target start)).memory (MultiplyVM.address target n u v+e.val)=
          s.memory (MultiplyVM.address target n u v+e.val) := by
      apply copyAfter_memory_outside_all
      intro i hi j hj f heq
      change i<m at hi
      change j<m at hj
      rw [frameCopy_targetAddress] at heq
      obtain ⟨hui,hvj,hef⟩ := MultiplyVM.address_component_injective hv
        (show start+j<n by omega) e.isLt f.isLt heq
      apply hin
      exact ⟨by omega,by omega,by omega,by omega⟩
    apply Complex.ext
    · exact congrArg realValue (by simpa only [Fin.val_zero,Nat.add_zero] using hmem 0)
    · exact congrArg realValue (by simpa only [Fin.val_one] using hmem 1)

theorem copy_program_frame_block {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (n m source target start u v : ℕ)
    (hInputs : Inputs s (frameCopyConfig n m source target start)) (hpc : s.pc=0)
    (hbound : start+m ≤ n) (hu : u<n) (hv : v<n)
    (hsep : Separated (frameCopyConfig n m source target start)) :
    MultiplyVM.memoryComplex (runFrom copyProgram A tape s ((20*m+4)*m+5)).memory target n u v=
      if h : start ≤ u ∧ u < start+m ∧ start ≤ v ∧ v < start+m then
        MultiplyVM.memoryComplex s.memory source m (u-start) (v-start)
      else MultiplyVM.memoryComplex s.memory target n u v := by
  have hRun := copy_steps A tape s (frameCopyConfig n m source target start) hInputs hpc
  change runFrom copyProgram A tape s ((20*m+4)*m+5)=copyAfter s (frameCopyConfig n m source target start) at hRun
  rw [hRun]
  exact copyAfter_frame_block s n m source target start u v hbound hu hv hsep
end SchurFormal.FrameStorage
