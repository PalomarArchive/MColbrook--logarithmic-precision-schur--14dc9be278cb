module
public import Schur.OutputCopy
public import Schur.InitialOutputMemory
public import Schur.StructuralLoopCallBounds
public import Schur.StructuralCallBounds
public import Schur.FiniteBlockExecution
public section
namespace SchurFormal.OutputAssemblyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-! Native32..36 hold n, mode, Q base, T base and output base. Mode0
initialises the prescribed (I,0) return. Nonzero mode copies Q and T into
the interleaved output format. Both paths return at250 with base36. -/
@[expose] def outputShape:ProgramShape:=⟨8,61,250,2⟩
instance outputShape_reals:NeZero outputShape.realRegisters:=⟨by decide⟩
instance outputShape_literals:NeZero outputShape.literals:=⟨by decide⟩
@[expose] def outputConstants (i:Fin 2):ℚ:=if i=0 then 0 else 1

@[expose] def makeOutputBlock (P:Program) (start:ℕ) (hL:start+(P.extraLabels+1)≤251)
    (ret:Fin (P.extraLabels+1)) (base:Fin (P.extraNaturals+3)) (hc:P.code ret=.halt base)
    (next:Fin 251) (hR:P.realRegisters≤8) (hN:P.extraNaturals+3≤64) (hC:P.literals≤2):
    FiniteBlock outputShape where
  source:=P
  reals:=labelOffset 0 (by change 0+P.realRegisters≤8;omega)
  naturals:=labelOffset 0 (by change 0+(P.extraNaturals+3)≤64;omega)
  labels:=labelOffset start hL
  literals:=labelOffset 0 (by change 0+P.literals≤2;omega)
  returnLabel:=ret
  returnBase:=base
  returnCode:=hc
  continuation:=next

@[expose] def outputZero:FiniteBlock outputShape:=
  makeOutputBlock FillVM.fillProgram 100 (by decide) 10 4 rfl 20 (by decide) (by decide) (by decide)
@[expose] def outputDiagonal:FiniteBlock outputShape:=
  makeOutputBlock StridedFillVM.stridedFillProgram 120 (by decide) 10 4 rfl 250 (by decide) (by decide) (by decide)
@[expose] def outputQ:FiniteBlock outputShape:=
  makeOutputBlock CopyVM.copyProgram 150 (by decide) 40 6 rfl 50 (by decide) (by decide) (by decide)
@[expose] def outputT:FiniteBlock outputShape:=
  makeOutputBlock CopyVM.copyProgram 200 (by decide) 40 6 rfl 250 (by decide) (by decide) (by decide)
@[expose] def outputBlocks:List (FiniteBlock outputShape):=[outputZero,outputDiagonal,outputQ,outputT]

@[expose] def outputFallback (pc:Fin 251):ShapeCode outputShape:=
  match pc.val with
  | 0=>.natural 40 0 1
  | 1=>.natural 41 1 2
  | 2=>.natural 42 2 3
  | 3=>.natural 43 4 4
  | 4=>.naturalArithmetic .mul 44 32 32 5
  | 5=>.naturalEqual 33 40 10 40
  | 10=>.literal 0 0 11
  | 11=>.naturalArithmetic .mul 3 44 43 12
  | 12=>.naturalArithmetic .add 4 36 40 100
  | 20=>.literal 0 1 21
  | 21=>.naturalArithmetic .add 3 32 40 22
  | 22=>.naturalArithmetic .add 4 36 40 23
  | 23=>.naturalArithmetic .add 46 32 41 24
  | 24=>.naturalArithmetic .mul 5 46 43 120
  | 40=>.naturalArithmetic .add 3 44 40 41
  | 41=>.naturalArithmetic .add 4 41 40 42
  | 42=>.naturalArithmetic .add 5 34 40 43
  | 43=>.naturalArithmetic .add 6 36 40 44
  | 44=>.naturalArithmetic .add 7 41 40 45
  | 45=>.naturalArithmetic .add 8 42 40 46
  | 46=>.naturalArithmetic .add 9 40 40 47
  | 47=>.naturalArithmetic .add 10 40 40 48
  | 48=>.naturalArithmetic .add 11 40 40 49
  | 49=>.naturalArithmetic .add 12 40 40 150
  | 50=>.naturalArithmetic .add 3 44 40 51
  | 51=>.naturalArithmetic .add 4 41 40 52
  | 52=>.naturalArithmetic .add 5 35 40 53
  | 53=>.naturalArithmetic .add 6 36 40 54
  | 54=>.naturalArithmetic .add 7 41 40 55
  | 55=>.naturalArithmetic .add 8 42 40 56
  | 56=>.naturalArithmetic .add 9 40 40 57
  | 57=>.naturalArithmetic .add 10 40 40 58
  | 58=>.naturalArithmetic .add 11 40 40 59
  | 59=>.naturalArithmetic .add 12 41 40 200
  | _=>.halt 36
@[expose] def outputProgram:Program:=linkedProgram outputShape outputConstants outputFallback outputBlocks
instance outputProgram_reals:NeZero outputProgram.realRegisters:=⟨by decide⟩
instance outputProgram_literals:NeZero outputProgram.literals:=⟨by decide⟩

@[expose] def OutputDisjoint (a b:FiniteBlock outputShape):Prop:=∀i j,a.labels i≠b.labels j
local instance outputDisjoint_decidable (a b:FiniteBlock outputShape):Decidable (OutputDisjoint a b):=by
  unfold OutputDisjoint
  infer_instance

theorem outputBlocks_pairwise:outputBlocks.Pairwise OutputDisjoint:=by decide

theorem output_prefix_disjoint (before after:List (FiniteBlock outputShape)) (block:FiniteBlock outputShape)
    (heq:outputBlocks=before++block::after):∀b∈before,∀i j,b.labels i≠block.labels j:=by
  have h:=outputBlocks_pairwise
  rw [heq] at h
  intro b hb i j
  exact (List.pairwise_append.mp h).2.2 b hb block (by simp) i j

@[expose] def outputZeroEmbedding:SubroutineEmbedding FillVM.fillProgram outputProgram:=by
  exact @finiteBlockEmbedding outputShape outputConstants outputFallback [] [outputDiagonal,outputQ,outputT] outputZero
    (by intro i;fin_cases i <;> rfl) (output_prefix_disjoint [] [outputDiagonal,outputQ,outputT] outputZero rfl)
@[expose] def outputDiagonalEmbedding:SubroutineEmbedding StridedFillVM.stridedFillProgram outputProgram:=by
  exact @finiteBlockEmbedding outputShape outputConstants outputFallback [outputZero] [outputQ,outputT] outputDiagonal
    (by intro i;fin_cases i <;> rfl) (output_prefix_disjoint [outputZero] [outputQ,outputT] outputDiagonal rfl)
@[expose] def outputQEmbedding:SubroutineEmbedding CopyVM.copyProgram outputProgram:=by
  exact @finiteBlockEmbedding outputShape outputConstants outputFallback [outputZero,outputDiagonal] [outputT] outputQ
    (by intro i;fin_cases i <;> rfl) (output_prefix_disjoint [outputZero,outputDiagonal] [outputT] outputQ rfl)
@[expose] def outputTEmbedding:SubroutineEmbedding CopyVM.copyProgram outputProgram:=by
  exact @finiteBlockEmbedding outputShape outputConstants outputFallback [outputZero,outputDiagonal,outputQ] [] outputT
    (by intro i;fin_cases i <;> rfl) (output_prefix_disjoint [outputZero,outputDiagonal,outputQ] [] outputT rfl)

end SchurFormal.OutputAssemblyVM
