module
public import Schur.RoundedTraceExecution
public import Schur.TraceRankExecution
public import Schur.FiniteBlockLinker
public import Schur.NativeExpressionCompilerLink
public section
namespace SchurFormal.TraceRankControllerVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[expose] def rankShape : ProgramShape := ⟨11,8,75,5⟩
instance : NeZero rankShape.realRegisters := ⟨by decide⟩

@[expose] def traceBlock : FiniteBlock rankShape where
  source := TraceSumVM.traceProgram
  reals := labelOffset 0 (by decide)
  naturals := labelOffset 0 (by decide)
  labels := labelOffset 20 (by decide)
  literals := labelOffset 4 (by decide)
  returnLabel := 14
  returnBase := 0
  returnCode := rfl
  continuation := 2

@[expose] def rankBlock : FiniteBlock rankShape where
  source := TraceRankVM.rankProgram
  reals := Function.Embedding.refl _
  naturals := labelOffset 0 (by decide)
  labels := labelOffset 40 (by decide)
  literals := Function.Embedding.refl _
  returnLabel := 31
  returnBase := 0
  returnCode := rfl
  continuation := 72

@[expose] def rankFallback (pc : Fin (rankShape.extraLabels+1)) : ShapeCode rankShape :=
  match pc.val with
  | 0 => .natural 10 0 1
  | 1 => .jump 20
  | 2 => .jump 40
  | 72 => .naturalEqual 8 10 73 74
  | 73 => .naturalLess 3 9 75 74
  | 75 => .natural 8 1 74
  | _ => .halt 0

@[expose] def rankProgram : Program := linkedProgram rankShape
  TraceRankVM.rankProgram.constants rankFallback [traceBlock,rankBlock]

instance : NeZero rankProgram.realRegisters := ⟨by decide⟩

theorem blocks_disjoint (i : Fin (TraceSumVM.traceProgram.extraLabels+1))
    (j : Fin (TraceRankVM.rankProgram.extraLabels+1)) :
    traceBlock.labels i ≠ rankBlock.labels j := by
  intro heq
  have hv := congrArg Fin.val heq
  change 20+i.val=40+j.val at hv
  have hi : i.val < 15 := i.isLt
  omega

@[expose] def traceEmbedding : SubroutineEmbedding TraceSumVM.traceProgram rankProgram :=
  finiteBlockEmbedding (s:=rankShape) TraceRankVM.rankProgram.constants rankFallback
    [] [rankBlock] traceBlock (fun i=>by fin_cases i;rfl) (by intro c hc;simp at hc)

@[expose] def rankEmbedding : SubroutineEmbedding TraceRankVM.rankProgram rankProgram :=
  finiteBlockEmbedding (s:=rankShape) TraceRankVM.rankProgram.constants rankFallback
    [traceBlock] [] rankBlock (fun _=>rfl) (by
      intro c hc i j
      simp only [List.mem_singleton] at hc
      subst c
      exact blocks_disjoint i j)

theorem rank_program_control (pc : Fin (rankShape.extraLabels+1))
    (hpc : pc.val < 20 ∨ 72 ≤ pc.val) : rankProgram.code pc=rankFallback pc := by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback (shape:=rankShape)
  intro b hb j heq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl
  · have hv := congrArg Fin.val heq
    change 20+j.val=pc.val at hv
    have hj : j.val < 15 := j.isLt
    omega
  · have hv := congrArg Fin.val heq
    change 40+j.val=pc.val at hv
    have hj : j.val < 32 := j.isLt
    omega

theorem rank_program_trace_return : rankProgram.code 34=.jump 2 :=
  linkedCode_return (s:=rankShape) rankFallback [] [rankBlock] traceBlock
    (by intro c hc;simp at hc)

theorem rank_program_rank_return : rankProgram.code 71=.jump 72 :=
  linkedCode_return (s:=rankShape) rankFallback [traceBlock] [] rankBlock
    (by intro c hc i j;simp only [List.mem_singleton] at hc;subst c;exact blocks_disjoint i j)

theorem rank_program_return : rankProgram.code 74=.halt 0 := by
  rw [rank_program_control 74 (by decide)]
  rfl

theorem trace_active (pc : Fin (TraceSumVM.traceProgram.extraLabels+1)) (hpc : pc ≠ 14) :
    traceEmbedding.active pc := hpc

theorem rank_active (pc : Fin (TraceRankVM.rankProgram.extraLabels+1)) (hpc : pc ≠ 31) :
    rankEmbedding.active pc := hpc

#print axioms blocks_disjoint
#print axioms rank_program_control
#print axioms rank_program_trace_return
#print axioms rank_program_rank_return
#print axioms rank_program_return
#print axioms trace_active
#print axioms rank_active
end SchurFormal.TraceRankControllerVM
