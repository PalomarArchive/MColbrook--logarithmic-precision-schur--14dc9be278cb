module
public import Schur.NativeExpressionCompilerKernel

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
  {bound : (Fin 3 → ℕ) → ℕ}

@[expose] def kernelShape (K : NativeKernel value safe bound) : ProgramShape where
  realRegisters := K.program.realRegisters
  extraNaturals := K.program.extraNaturals + 4
  extraLabels := K.program.extraLabels + 8
  literals := K.program.literals

@[expose] def kernelNatBank (K : NativeKernel value safe bound) :
    Fin (K.program.extraNaturals + 3) ↪ Fin ((kernelShape K).extraNaturals + 3) :=
  labelOffset 4 (by dsimp [kernelShape]; omega)

@[expose] def kernelLabels (K : NativeKernel value safe bound) :
    Fin (K.program.extraLabels + 1) ↪ Fin ((kernelShape K).extraLabels + 1) :=
  labelOffset 5 (by dsimp [kernelShape]; omega)

@[expose] def kernelInput (K : NativeKernel value safe bound) (i : Fin 3) :
    Fin ((kernelShape K).extraNaturals + 3) := ⟨i.val, by dsimp [kernelShape]; omega⟩

@[expose] def kernelOutput (K : NativeKernel value safe bound) :
    Fin ((kernelShape K).extraNaturals + 3) := ⟨3, by dsimp [kernelShape]; omega⟩

@[expose] def kernelArgument (K : NativeKernel value safe bound) (i : Fin 3) :
    Fin ((kernelShape K).extraNaturals + 3) := kernelNatBank K (K.arguments i)

@[expose] def kernelBase (K : NativeKernel value safe bound) :
    Fin ((kernelShape K).extraNaturals + 3) := kernelNatBank K K.baseRegister

@[expose] def kernelPrefixLabel (K : NativeKernel value safe bound) (i : Fin 5) :
    Fin ((kernelShape K).extraLabels + 1) := ⟨i.val, by dsimp [kernelShape]; omega⟩

@[expose] def kernelCopyLabel (K : NativeKernel value safe bound) :
    Fin ((kernelShape K).extraLabels + 1) :=
  ⟨K.program.extraLabels + 6, by dsimp [kernelShape]; omega⟩

@[expose] def kernelCopyNext (K : NativeKernel value safe bound) :
    Fin ((kernelShape K).extraLabels + 1) :=
  ⟨K.program.extraLabels + 7, by dsimp [kernelShape]; omega⟩

@[expose] def kernelReturn (K : NativeKernel value safe bound) :
    Fin ((kernelShape K).extraLabels + 1) :=
  ⟨K.program.extraLabels + 8, by dsimp [kernelShape]; omega⟩

@[expose] def kernelPrefixCode (K : NativeKernel value safe bound) (i : Fin 5) :
    ShapeCode (kernelShape K) :=
  match i.val with
  | 0 => .natural (kernelOutput K) 0 (kernelPrefixLabel K 1)
  | 1 => .naturalArithmetic .add (kernelArgument K 0) (kernelInput K 0) (kernelOutput K)
      (kernelPrefixLabel K 2)
  | 2 => .naturalArithmetic .add (kernelArgument K 1) (kernelInput K 1) (kernelOutput K)
      (kernelPrefixLabel K 3)
  | 3 => .naturalArithmetic .add (kernelArgument K 2) (kernelInput K 2) (kernelOutput K)
      (kernelPrefixLabel K 4)
  | _ => .natural (kernelBase K) K.baseValue (kernelLabels K 0)

@[expose] def kernelFallback (K : NativeKernel value safe bound)
    (pc : Fin ((kernelShape K).extraLabels + 1)) : ShapeCode (kernelShape K) :=
  if hp : pc.val < 5 then kernelPrefixCode K ⟨pc.val, hp⟩ else
    if pc = kernelCopyLabel K then .natural (kernelOutput K) 0 (kernelCopyNext K) else
      if pc = kernelCopyNext K then
        .naturalArithmetic .add (kernelOutput K) (kernelNatBank K K.output) (kernelOutput K)
          (kernelReturn K)
      else .halt (kernelOutput K)

@[expose] def kernelBlock (K : NativeKernel value safe bound) : FiniteBlock (kernelShape K) where
  source := K.program
  reals := Function.Embedding.refl _
  naturals := kernelNatBank K
  labels := kernelLabels K
  literals := Function.Embedding.refl _
  returnLabel := K.returnPC
  returnBase := K.output
  returnCode := K.returnCode
  continuation := kernelCopyLabel K

@[expose] def kernelProgram (K : NativeKernel value safe bound) : Program :=
  linkedProgram (kernelShape K) K.program.constants (kernelFallback K) [kernelBlock K]

@[expose] def kernelEmbedding (K : NativeKernel value safe bound) :
    SubroutineEmbedding K.program (kernelProgram K) :=
  finiteBlockEmbedding (s := kernelShape K) K.program.constants (kernelFallback K) [] []
    (kernelBlock K) (fun _ => rfl) (by intro b hb; simp at hb)

theorem kernel_native_val (K : NativeKernel value safe bound)
    (i : Fin (K.program.extraNaturals + 3)) : (kernelNatBank K i).val = 4 + i.val := rfl

theorem kernelInput_ne_native (K : NativeKernel value safe bound)
    (i : Fin 3) (j : Fin (K.program.extraNaturals + 3)) :
    kernelInput K i ≠ kernelNatBank K j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 4 + j.val at hv
  omega

theorem kernelOutput_ne_native (K : NativeKernel value safe bound)
    (j : Fin (K.program.extraNaturals + 3)) : kernelOutput K ≠ kernelNatBank K j := by
  intro h
  have hv := congrArg Fin.val h
  change 3 = 4 + j.val at hv
  omega

theorem kernelNative_ne_input (K : NativeKernel value safe bound)
    (j : Fin (K.program.extraNaturals + 3)) (i : Fin 3) :
    kernelNatBank K j ≠ kernelInput K i := (kernelInput_ne_native K i j).symm

theorem kernelNative_ne_output (K : NativeKernel value safe bound)
    (j : Fin (K.program.extraNaturals + 3)) : kernelNatBank K j ≠ kernelOutput K :=
  (kernelOutput_ne_native K j).symm

theorem kernelInput_ne_output (K : NativeKernel value safe bound) (i : Fin 3) :
    kernelInput K i ≠ kernelOutput K := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 3 at hv
  omega

theorem kernel_program_prefix (K : NativeKernel value safe bound) (i : Fin 5) :
    (kernelProgram K).code (kernelPrefixLabel K i) = kernelPrefixCode K i := by
  have hout : ∀ b ∈ [kernelBlock K], ∀ j, b.labels j ≠ kernelPrefixLabel K i := by
    intro b hb j heq
    simp only [List.mem_singleton] at hb
    subst b
    have hv := congrArg Fin.val heq
    change 5 + j.val = i.val at hv
    omega
  have h := linkedCode_fallback (shape := kernelShape K) (kernelFallback K) [kernelBlock K]
    (kernelPrefixLabel K i) hout
  exact h.trans (by simp [kernelFallback, kernelPrefixLabel, i.isLt])

theorem kernel_program_after (K : NativeKernel value safe bound)
    (pc : Fin ((kernelShape K).extraLabels + 1))
    (hpc : K.program.extraLabels + 6 ≤ pc.val) :
    (kernelProgram K).code pc = kernelFallback K pc := by
  apply linkedCode_fallback (shape := kernelShape K)
  intro b hb j heq
  simp only [List.mem_singleton] at hb
  subst b
  have hv := congrArg Fin.val heq
  change 5 + j.val = pc.val at hv
  have hj : j.val < K.program.extraLabels + 1 := j.isLt
  omega

theorem kernel_program_copy (K : NativeKernel value safe bound) :
    (kernelProgram K).code (kernelCopyLabel K) =
      .natural (kernelOutput K) 0 (kernelCopyNext K) := by
  rw [kernel_program_after K _ (by change _ ≤ K.program.extraLabels + 6; omega)]
  simp [kernelFallback, kernelCopyLabel]

theorem kernel_program_copyNext (K : NativeKernel value safe bound) :
    (kernelProgram K).code (kernelCopyNext K) =
      .naturalArithmetic .add (kernelOutput K) (kernelNatBank K K.output) (kernelOutput K)
        (kernelReturn K) := by
  rw [kernel_program_after K _ (by change _ ≤ K.program.extraLabels + 7; omega)]
  have hne : kernelCopyNext K ≠ kernelCopyLabel K := by
    intro h
    have hv := congrArg Fin.val h
    change K.program.extraLabels + 7 = K.program.extraLabels + 6 at hv
    omega
  simp [kernelFallback, kernelCopyNext, kernelCopyLabel]

theorem kernel_program_return (K : NativeKernel value safe bound) :
    (kernelProgram K).code (kernelReturn K) = .halt (kernelOutput K) := by
  rw [kernel_program_after K _ (by change _ ≤ K.program.extraLabels + 8; omega)]
  have hn1 : kernelReturn K ≠ kernelCopyLabel K := by
    intro h
    have hv := congrArg Fin.val h
    change K.program.extraLabels + 8 = K.program.extraLabels + 6 at hv
    omega
  have hn2 : kernelReturn K ≠ kernelCopyNext K := by
    intro h
    have hv := congrArg Fin.val h
    change K.program.extraLabels + 8 = K.program.extraLabels + 7 at hv
    omega
  simp [kernelFallback, kernelReturn, kernelCopyNext, kernelCopyLabel]

theorem kernelProgram_scalar (K : NativeKernel value safe bound)
    (pc : Fin ((kernelProgram K).extraLabels + 1)) :
    ScalarOnly ((kernelProgram K).code pc) := by
  apply linkedCode_scalar (shape := kernelShape K)
  · intro i
    unfold kernelFallback
    split
    · unfold kernelPrefixCode
      split <;> trivial
    · split
      · trivial
      · split <;> trivial
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    intro i
    exact NativeOnly.scalar _ (K.native i)

theorem kernelPrefixLabel_zero (K : NativeKernel value safe bound) :
    kernelPrefixLabel K 0 = 0 := by apply Fin.ext; rfl

#print axioms kernel_native_val
#print axioms kernelInput_ne_native
#print axioms kernelOutput_ne_native
#print axioms kernelNative_ne_input
#print axioms kernelNative_ne_output
#print axioms kernelInput_ne_output
#print axioms kernel_program_prefix
#print axioms kernel_program_after
#print axioms kernel_program_copy
#print axioms kernel_program_copyNext
#print axioms kernel_program_return
#print axioms kernelProgram_scalar
#print axioms kernelPrefixLabel_zero
end SchurFormal.NativeControl.Compiler
