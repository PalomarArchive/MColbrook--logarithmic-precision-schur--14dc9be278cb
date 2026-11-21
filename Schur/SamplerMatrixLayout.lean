module
public import Schur.SamplerCachedKernel
public import Schur.FiniteBlockExecution
public import Schur.SubroutineFrame
public import Schur.NativeExpressionCompilerLink
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.SamplerEntryVM
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def matrixShape : ProgramShape where
  realRegisters:=32
  extraNaturals:=61
  extraLabels:=449
  literals:=5

instance : NeZero matrixShape.realRegisters := ⟨by change (32:ℕ)≠0;decide⟩

@[expose] def entryNatBank : Fin (cachedEntryProgram.extraNaturals+3) ↪
    Fin (matrixShape.extraNaturals+3) := labelOffset 32 (by decide)

@[expose] def entryLabels : Fin (cachedEntryProgram.extraLabels+1) ↪
    Fin (matrixShape.extraLabels+1) := labelOffset 30 (by decide)

@[expose] def matrixFallback (pc:Fin (matrixShape.extraLabels+1)) : ShapeCode matrixShape :=
  match pc.val with
  | 0=>.natural 10 0 1
  | 1=>.natural 11 1 2
  | 2=>.natural 12 2 3
  | 3=>.natural 13 0 4
  | 4=>.natural 15 0 5
  | 5=>.naturalArithmetic .add 16 8 6 6
  | 6=>.naturalLess 9 16 445 19
  | 19=>.jump 7
  | 7=>.naturalLess 13 6 8 448
  | 8=>.naturalArithmetic .add 52 3 10 9
  | 9=>.naturalArithmetic .add 53 4 10 10
  | 10=>.naturalArithmetic .add 54 5 10 30
  | 11=>.naturalArithmetic .add 13 13 11 7
  | 441=>.naturalEqual 55 10 442 445
  | 442=>.naturalArithmetic .mul 14 13 12 443
  | 443=>.naturalArithmetic .add 14 7 14 444
  | 444=>.store 14 26 446
  | 446=>.naturalArithmetic .add 14 14 11 447
  | 447=>.store 14 27 11
  | 445=>.natural 15 1 449
  | 448=>.naturalArithmetic .add 8 16 10 449
  | _=>.halt 0

@[expose] def matrixEntryBlock : FiniteBlock matrixShape where
  source:=cachedEntryProgram
  reals:=Function.Embedding.refl _
  naturals:=entryNatBank
  labels:=entryLabels
  literals:=Function.Embedding.refl _
  returnLabel:=410
  returnBase:=0
  returnCode:=entry_control_code cachedEntryFallback 410 (by decide)
  continuation:=441

@[expose] def matrixProgram : Program :=
  linkedProgram matrixShape cachedEntryProgram.constants matrixFallback [matrixEntryBlock]

@[expose] def matrixEntryEmbedding : SubroutineEmbedding cachedEntryProgram matrixProgram :=
  finiteBlockEmbedding (s:=matrixShape) cachedEntryProgram.constants matrixFallback [] []
    matrixEntryBlock (fun _=>rfl) (by intro b hb;simp at hb)

instance : NeZero matrixProgram.realRegisters := ⟨by decide⟩

theorem matrix_program_control (pc:Fin (matrixShape.extraLabels+1))
    (hpc:pc.val<30 ∨ 441 ≤ pc.val) :
    matrixProgram.code pc=matrixFallback pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=matrixShape)
  intro b hb j heq
  simp only [List.mem_singleton] at hb
  subst b
  have hv:=congrArg Fin.val heq
  change 30+j.val=pc.val at hv
  have hj:j.val<411 := j.isLt
  omega

theorem matrix_program_entry_return : matrixProgram.code 440=.jump 441 := by
  have h:=linkedCode_return (s:=matrixShape) matrixFallback [] [] matrixEntryBlock
    (by intro b hb;simp at hb)
  exact h

theorem matrix_program_descriptor : matrixProgram.code 19=.jump 7 := by
  rw [matrix_program_control 19 (by decide)]
  rfl

theorem matrix_program_return : matrixProgram.code 449=.halt 0 := by
  rw [matrix_program_control 449 (by decide)]
  rfl

theorem matrix_entry_native_value (r:Fin (cachedEntryProgram.extraNaturals+3)) :
    (matrixEntryEmbedding.naturals r).val=32+r.val := rfl

theorem matrix_entry_label_value (pc:Fin (cachedEntryProgram.extraLabels+1)) :
    (matrixEntryEmbedding.labels pc).val=30+pc.val := rfl

theorem matrix_entry_active (pc:Fin (cachedEntryProgram.extraLabels+1)) (hpc:pc≠410) :
    matrixEntryEmbedding.active pc := hpc

#print axioms matrix_program_control
#print axioms matrix_program_entry_return
#print axioms matrix_program_descriptor
#print axioms matrix_program_return
#print axioms matrix_entry_native_value
#print axioms matrix_entry_label_value
#print axioms matrix_entry_active
end SchurFormal.SamplerMatrixVM
