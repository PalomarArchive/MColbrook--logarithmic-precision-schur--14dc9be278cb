module
public import Schur.FillProgram
public import Schur.CopyProgram
public import Schur.FiniteBlockExecution
public import Schur.NativeExpressionCompilerLink
public section
namespace SchurFormal.BFSInitializationVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

/-- Zero the whole new frame matrix, then snapshot the old boundary buffer.
The marker buffers each reserve 2(n+1) real components. -/
@[expose] def initializationShape : ProgramShape where
  realRegisters := 2
  extraNaturals := 33
  extraLabels := 90
  literals := 1

@[expose] def initializationFallback (pc : Fin (initializationShape.extraLabels+1)) :
    ShapeCode initializationShape :=
  match pc.val with
    | 0 => .natural 12 2 1
    | 1 => .natural 13 0 2
    | 2 => .natural 14 1 3
    | 3 => .naturalArithmetic .mul 19 0 0 4
    | 4 => .naturalArithmetic .mul 19 19 12 5
    | 5 => .naturalArithmetic .add 20 4 13 20
    | 6 => .naturalArithmetic .add 19 0 14 7
    | 7 => .naturalArithmetic .add 20 14 13 8
    | 8 => .naturalArithmetic .add 21 5 13 9
    | 9 => .naturalArithmetic .add 22 6 13 10
    | 10 => .naturalArithmetic .add 23 14 13 11
    | 11 => .naturalArithmetic .add 24 14 13 12
    | 12 => .naturalArithmetic .add 25 13 13 13
    | 13 => .naturalArithmetic .add 26 13 13 14
    | 14 => .naturalArithmetic .add 27 13 13 15
    | 15 => .naturalArithmetic .add 28 13 13 40
    | _ => .halt 0

@[expose] def initializationFillBlock : FiniteBlock initializationShape where
  source := FillVM.fillProgram
  reals := labelOffset 0 (by decide)
  naturals := labelOffset 16 (by decide)
  labels := labelOffset 20 (by decide)
  literals := Function.Embedding.refl _
  returnLabel := 10
  returnBase := 4
  returnCode := rfl
  continuation := 6

@[expose] def initializationCopyBlock : FiniteBlock initializationShape where
  source := CopyVM.copyProgram
  reals := Function.Embedding.refl _
  naturals := labelOffset 16 (by decide)
  labels := labelOffset 40 (by decide)
  literals := Function.Embedding.refl _
  returnLabel := 40
  returnBase := 6
  returnCode := rfl
  continuation := 90

@[expose] def initializationProgram : Program :=
  linkedProgram initializationShape (fun _ => 0) initializationFallback
    [initializationFillBlock,initializationCopyBlock]

instance initializationProgram_realRegisters_neZero : NeZero initializationProgram.realRegisters :=
  ⟨by change (2 : ℕ)≠0; decide⟩

theorem initialization_block_disjoint (i : Fin (FillVM.fillProgram.extraLabels+1))
    (j : Fin (CopyVM.copyProgram.extraLabels+1)) :
    initializationFillBlock.labels i≠initializationCopyBlock.labels j := by
  intro h
  have hv := congrArg Fin.val h
  change 20+i.val=40+j.val at hv
  have hi : i.val<11 := i.isLt
  omega

@[expose] def initializationFillEmbedding : SubroutineEmbedding FillVM.fillProgram initializationProgram :=
  finiteBlockEmbedding (s:=initializationShape) (fun _ => 0) initializationFallback [] [initializationCopyBlock]
    initializationFillBlock (fun _ => rfl) (by intro c hc; simp at hc)

@[expose] def initializationCopyEmbedding : SubroutineEmbedding CopyVM.copyProgram initializationProgram :=
  finiteBlockEmbedding (s:=initializationShape) (fun _ => 0) initializationFallback [initializationFillBlock] []
    initializationCopyBlock (fun _ => rfl) (by
      intro c hc i j
      simp only [List.mem_singleton] at hc
      subst c
      exact initialization_block_disjoint i j)

theorem initialization_control (pc : Fin (initializationShape.extraLabels+1))
    (hpc : pc.val<20 ∨ 80<pc.val) :
    initializationProgram.code pc=initializationFallback pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=initializationShape)
  intro b hb i heq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · have hv := congrArg Fin.val heq
    change 20+i.val=pc.val at hv
    have hi : i.val<11 := i.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 40+i.val=pc.val at hv
    have hi : i.val<41 := i.isLt
    omega

theorem initialization_fill_return : initializationProgram.code 30=.jump 6 := by
  exact linkedCode_return initializationFallback [] [initializationCopyBlock] initializationFillBlock
    (by intro c hc; simp at hc)

theorem initialization_copy_return : initializationProgram.code 80=.jump 90 := by
  exact linkedCode_return initializationFallback [initializationFillBlock] [] initializationCopyBlock
    (by
      intro c hc i j
      simp only [List.mem_singleton] at hc
      subst c
      exact initialization_block_disjoint i j)

theorem initialization_return : initializationProgram.code 90=.halt 0 := by
  rw [initialization_control 90 (by decide)]
  rfl

theorem initialization_fill_native_value (r : Fin (FillVM.fillProgram.extraNaturals+3)) :
    (initializationFillEmbedding.naturals r).val=16+r.val := rfl

theorem initialization_copy_native_value (r : Fin (CopyVM.copyProgram.extraNaturals+3)) :
    (initializationCopyEmbedding.naturals r).val=16+r.val := rfl
end SchurFormal.BFSInitializationVM
