module
public import Schur.NativeExpressionCompilerKernelLayout

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
  {bound : (Fin 3 → ℕ) → ℕ}

@[expose] def kernelPrepared (K : NativeKernel value safe bound)
    (s : MachineState (kernelProgram K)) : MachineState (kernelProgram K) :=
  {s with
    pc := kernelLabels K 0
    naturals := Function.update
      (Function.update
        (Function.update
          (Function.update (Function.update s.naturals (kernelOutput K) 0)
            (kernelArgument K 0) (s.naturals (kernelInput K 0)))
          (kernelArgument K 1) (s.naturals (kernelInput K 1)))
        (kernelArgument K 2) (s.naturals (kernelInput K 2)))
      (kernelBase K) K.baseValue}

theorem kernelPrepared_frame (K : NativeKernel value safe bound)
    (s : MachineState (kernelProgram K)) : NaturalFrame s (kernelPrepared K s) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · intro i
    change (kernelPrepared K s).naturals (kernelInput K i) = s.naturals (kernelInput K i)
    simp [kernelPrepared, kernelArgument, kernelBase,
      kernelInput_ne_native, kernelInput_ne_output]

theorem kernelPrepared_arguments (K : NativeKernel value safe bound)
    (s : MachineState (kernelProgram K)) (i : Fin 3) :
    (kernelPrepared K s).naturals (kernelArgument K i) = s.naturals (kernelInput K i) := by
  fin_cases i
  all_goals simp [kernelPrepared, kernelArgument, kernelBase,
    (kernelNatBank K).injective.eq_iff, K.arguments.injective.eq_iff,
    K.baseFree, kernelNative_ne_output]

theorem kernelPrepared_base (K : NativeKernel value safe bound)
    (s : MachineState (kernelProgram K)) :
    (kernelPrepared K s).naturals (kernelBase K) = K.baseValue := by
  simp [kernelPrepared]

theorem kernelPrefix_steps (K : NativeKernel value safe bound) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (kernelProgram K)) (hpc : s.pc = 0)
    (hs : s.status = .running) :
    runFrom (kernelProgram K) A tape s 5 = kernelPrepared K s := by
  have hp : s.pc = kernelPrefixLabel K 0 := by rw [kernelPrefixLabel_zero]; exact hpc
  have hc0 := kernel_program_prefix K 0
  have hc1 := kernel_program_prefix K 1
  have hc2 := kernel_program_prefix K 2
  have hc3 := kernel_program_prefix K 3
  have hc4 := kernel_program_prefix K 4
  simp only [kernelPrefixCode] at hc0 hc1 hc2 hc3 hc4
  simp [runFrom, transition, hp, hs, hc0, hc1, hc2, hc3, hc4,
    kernelPrepared, kernelArgument, kernelBase, kernelInput_ne_native,
    kernelOutput_ne_native, kernelInput_ne_output, naturalOperation]

theorem kernelPrepared_bound (K : NativeKernel value safe bound)
    (s : MachineState (kernelProgram K)) (M : ℕ)
    (hM : ∀ r, s.naturals r ≤ M) (hbase : K.baseValue ≤ M) :
    ∀ r, (kernelPrepared K s).naturals r ≤ M := by
  intro r
  simp only [kernelPrepared, Function.update_apply]
  split_ifs <;> first | exact hbase | exact hM _ | omega

#print axioms kernelPrepared_frame
#print axioms kernelPrepared_arguments
#print axioms kernelPrepared_base
#print axioms kernelPrefix_steps
#print axioms kernelPrepared_bound
end SchurFormal.NativeControl.Compiler
