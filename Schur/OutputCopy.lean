module
public import Schur.CopyOutside
public section
namespace SchurFormal
open CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] def outputCopyConfig (n source target : ℕ) (side : Fin 2) : CopyVM.Config where
  rows:=n*n
  cols:=1
  source:=source
  target:=target
  sourceStride:=1
  targetStride:=2
  sourceRow:=0
  sourceCol:=0
  targetRow:=0
  targetCol:=side.val

@[expose] noncomputable def outputMatrix (memory : ℕ → BinaryFloat)
    (base n : ℕ) (side : Fin 2) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => MultiplyVM.memoryComplex memory base 2 (n*i.val+j.val) side.val

theorem representedOutput_eq_outputMatrix {n : ℕ} {P : Program}
    (s : MachineState P) (base : ℕ) (hs : s.status=.halted base) :
    representedOutput (n:=n) s=
      (outputMatrix s.memory base n 0,outputMatrix s.memory base n 1) := by
  apply Prod.ext
  all_goals
    funext i j
    apply Complex.ext
    all_goals
      simp only [representedOutput,hs,outputMatrix,MultiplyVM.memoryComplex,
        MultiplyVM.address,Fin.val_zero,Fin.val_one,Complex.re,Complex.im]
      congr 2 <;> ring

theorem outputCopy_targetAddress (n source target : ℕ) (side : Fin 2) (k : ℕ) :
    targetAddress (outputCopyConfig n source target side) k 0=
      MultiplyVM.address target 2 k side.val := by
  simp [targetAddress,outputCopyConfig]

theorem outputCopy_sourceAddress (n source target : ℕ) (side : Fin 2) (i j : Fin n) :
    sourceAddress (outputCopyConfig n source target side) (n*i.val+j.val) 0=
      MultiplyVM.address source n i.val j.val := by
  simp [sourceAddress,outputCopyConfig,MultiplyVM.address]

theorem copyAfter_outputMatrix (s : MachineState copyProgram)
    (n source target : ℕ) (side : Fin 2)
    (hsep : Separated (outputCopyConfig n source target side)) :
    outputMatrix (copyAfter s (outputCopyConfig n source target side)).memory
      target n side =
      fun i j => MultiplyVM.memoryComplex s.memory source n i.val j.val := by
  funext i j
  have hflat:=MultiplyVM.flatIndex_lt i.isLt j.isLt
  have hs : (outputCopyConfig n source target side).targetCol+
      (outputCopyConfig n source target side).cols ≤
        (outputCopyConfig n source target side).targetStride := by
    change side.val+1≤2
    omega
  have hre:=copyAfter_target_component s _ hsep hs (n*i.val+j.val) 0 hflat
    (by decide : 0<1) 0
  have him:=copyAfter_target_component s _ hsep hs (n*i.val+j.val) 0 hflat
    (by decide : 0<1) 1
  apply Complex.ext
  · exact congrArg realValue (by
      simpa only [outputCopy_targetAddress,outputCopy_sourceAddress,
        Fin.val_zero,Nat.add_zero] using hre)
  · exact congrArg realValue (by
      simpa only [outputCopy_targetAddress,outputCopy_sourceAddress,Fin.val_one] using him)

theorem copyAfter_preserves_other_output (s : MachineState copyProgram)
    (n source target : ℕ) (side other : Fin 2) (hne : side≠other) :
    outputMatrix (copyAfter s (outputCopyConfig n source target side)).memory
      target n other=outputMatrix s.memory target n other := by
  funext i j
  have hout (e : Fin 2) :
      (copyAfter s (outputCopyConfig n source target side)).memory
        (MultiplyVM.address target 2 (n*i.val+j.val) other.val+e.val)=
      s.memory (MultiplyVM.address target 2 (n*i.val+j.val) other.val+e.val) := by
    apply copyAfter_memory_outside_all
    intro u hu v hv f
    have hv0:v=0:=by change v<1 at hv;omega
    subst v
    rw [outputCopy_targetAddress]
    have he:=e.isLt
    have hf:=f.isLt
    fin_cases side <;> fin_cases other <;>
      simp only [ne_eq,Fin.isValue,Fin.mk.injEq,Fin.val_zero,Fin.val_one] at hne ⊢
    all_goals try contradiction
    all_goals dsimp [MultiplyVM.address];omega
  apply Complex.ext
  · exact congrArg realValue (by simpa only [Fin.val_zero,Nat.add_zero] using hout 0)
  · exact congrArg realValue (by simpa only [Fin.val_one] using hout 1)

end SchurFormal
