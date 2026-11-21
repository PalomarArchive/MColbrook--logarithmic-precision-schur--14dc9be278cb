module
public import Schur.NativeExpressionCompilerKernelPrefix

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
  {bound : (Fin 3 → ℕ) → ℕ}

theorem kernel_return_step (K : NativeKernel value safe bound) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (kernelProgram K))
    (hp : s.pc = (kernelEmbedding K).labels K.returnPC)
    (hs : s.status = .running) :
    transition (kernelProgram K) A tape s = {s with pc := kernelCopyLabel K} := by
  exact finiteBlock_return_step (shape := kernelShape K) K.program.constants
    (kernelFallback K) [] [] (kernelBlock K) (by intro b hb; simp at hb) A tape s hp hs

theorem kernelCopy_evaluate (K : NativeKernel value safe bound) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (kernelProgram K)) (hpc : s.pc = kernelCopyLabel K)
    (hs : s.status = .running) :
    EvaluationResult (kernelOutput K) (kernelReturn K) s
      (runFrom (kernelProgram K) A tape s 2) (s.naturals (kernelNatBank K K.output)) := by
  have hc : (kernelProgram K).code s.pc =
      .natural (kernelOutput K) 0 (kernelCopyNext K) := by
    rw [hpc]; exact kernel_program_copy K
  have hfirst := naturalLiteral_result A tape s hs (kernelOutput K) 0
    (kernelCopyNext K) (by change 3 ≤ 3; omega) hc
  let t := transition (kernelProgram K) A tape s
  have hc2 : (kernelProgram K).code t.pc =
      .naturalArithmetic .add (kernelOutput K) (kernelNatBank K K.output)
        (kernelOutput K) (kernelReturn K) := by
    rw [hfirst.pc]; exact kernel_program_copyNext K
  have hsecond := naturalArithmetic_result A tape t hfirst.status .add
    (kernelOutput K) (kernelNatBank K K.output) (kernelOutput K)
    (kernelReturn K) (by change 3 ≤ 3; omega) hc2 (by simp)
  have hkeep : t.naturals (kernelNatBank K K.output) =
      s.naturals (kernelNatBank K K.output) := by
    simp [t, transition, hs, hc, kernelNative_ne_output]
  have hzero : t.naturals (kernelOutput K) = 0 := hfirst.value
  have hvalue : (transition (kernelProgram K) A tape t).naturals (kernelOutput K) =
      s.naturals (kernelNatBank K K.output) := by
    simpa only [naturalOperation, hkeep, hzero, Nat.add_zero] using hsecond.value
  exact ⟨hsecond.pc, hsecond.status, hvalue, hfirst.frame.trans hsecond.frame⟩

theorem kernelProgram_evaluate (K : NativeKernel value safe bound)
    (args : Fin 3 → ℕ) (hSafe : safe args) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (kernelProgram K)) (hpc : s.pc = 0)
    (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (inputRegister (kernelProgram K) i) = args i) :
    ∃ steps : ℕ, steps ≤ bound args + 8 ∧
      EvaluationResult (kernelOutput K) (kernelReturn K) s
        (runFrom (kernelProgram K) A tape s steps) (value args) := by
  let prepared := kernelPrepared K s
  let src := projectState (kernelEmbedding K).toRegisterEmbedding 0 prepared
  have hsrcArgs : ∀ i : Fin 3, src.naturals (K.arguments i) = args i := by
    intro i
    exact (kernelPrepared_arguments K s i).trans (hargs i)
  have hsrcBase : src.naturals K.baseRegister = K.baseValue := kernelPrepared_base K s
  obtain ⟨ks, hks, hsrc⟩ := K.correct args hSafe A tape src rfl hs hsrcArgs hsrcBase
  have hprivate : ∀ i : Fin 3, ∀ j,
      (kernelEmbedding K).naturals j ≠ inputRegister (kernelProgram K) i := by
    intro i j
    exact kernelNative_ne_input K j i
  have hcall := private_scalar_subroutine_call (kernelEmbedding K) K.returnPC K.output
    K.returnCode (fun pc h => h) K.native hprivate A tape prepared ks (value args) rfl
    ⟨hsrc.pc, hsrc.status, hsrc.value⟩
  let t1 := runFrom (kernelProgram K) A tape prepared ks
  let t2 : MachineState (kernelProgram K) := {t1 with pc := kernelCopyLabel K}
  have hrunNative : runFrom (kernelProgram K) A tape s (5 + ks) = t1 := by
    rw [runFrom_add, kernelPrefix_steps K A tape s hpc hs]
  have hjump : runFrom (kernelProgram K) A tape t1 1 = t2 := by
    exact kernel_return_step K A tape t1 hcall.1.pc hcall.1.status
  have hcopy := kernelCopy_evaluate K A tape t2 rfl hcall.1.status
  have hrun : runFrom (kernelProgram K) A tape s (5 + ks + 1 + 2) =
      runFrom (kernelProgram K) A tape t2 2 := by
    rw [runFrom_add, runFrom_add, hrunNative, hjump]
  refine ⟨5 + ks + 1 + 2, by omega, ?_⟩
  rw [hrun]
  refine ⟨hcopy.pc, hcopy.status, ?_, ?_⟩
  · exact hcopy.value.trans hcall.1.value
  · exact ((kernelPrepared_frame K s).trans hcall.1.frame).trans
      ((NaturalFrame.change_pc t1 _).trans hcopy.frame)

@[expose] def kernelEvaluator (K : NativeKernel value safe bound) :
    Evaluator value safe (fun args => bound args + 8) where
  program := kernelProgram K
  output := kernelOutput K
  outputIndex := rfl
  returnPC := kernelReturn K
  returnCode := kernel_program_return K
  scalar := kernelProgram_scalar K
  correct := kernelProgram_evaluate K

#print axioms kernel_return_step
#print axioms kernelCopy_evaluate
#print axioms kernelProgram_evaluate
#print axioms kernelEvaluator
end SchurFormal.NativeControl.Compiler
