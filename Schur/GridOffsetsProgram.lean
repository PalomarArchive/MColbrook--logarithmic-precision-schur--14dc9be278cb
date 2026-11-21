module
public import Schur.SamplerWordPairBounds
public import Schur.FiniteBlockExecution
public import Schur.QRLinkedLiteralBounds
public import Schur.ExactRepresentation
public section
namespace SchurFormal.GridOffsetsVM
open Operational NativeControl.Compiler SamplerWordPairVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! Native16 holds mG and real8 holds the exact grid spacing. Native11/12
retain the two sampled words, real9/10 hold their scaled offsets. -/
@[expose] def gridShape:ProgramShape:=⟨16,29,60,0⟩
instance gridShape_reals:NeZero gridShape.realRegisters:=⟨by decide⟩
@[expose] def gridConstants:Fin gridShape.literals→ℚ:=Fin.elim0
@[expose] def gridPair:FiniteBlock gridShape where
  source:=pairProgram
  reals:=labelOffset 0 (by decide)
  naturals:=labelOffset 0 (by decide)
  labels:=labelOffset 10 (by decide)
  literals:=labelOffset 0 (by decide)
  returnLabel:=39
  returnBase:=0
  returnCode:=pair_code_outside 39 (Or.inr (Or.inr (by decide)))
  continuation:=50
@[expose] def gridBlocks:List (FiniteBlock gridShape):=[gridPair]
@[expose] def gridFallback (pc:Fin 61):ShapeCode gridShape:=
  match pc.val with
  | 0=>.natural 24 0 1
  | 1=>.naturalArithmetic .add 3 16 24 10
  | 50=>.arithmetic .mul 9 2 8 51
  | 51=>.arithmetic .mul 10 3 8 60
  | _=>.halt 24
@[expose] def gridProgram:Program:=linkedProgram gridShape gridConstants gridFallback gridBlocks
instance gridProgram_reals:NeZero gridProgram.realRegisters:=⟨by decide⟩

@[expose] def gridPairEmbedding:SubroutineEmbedding pairProgram gridProgram:=by
  exact @finiteBlockEmbedding gridShape gridConstants gridFallback [] [] gridPair
    (by intro i;exact Fin.elim0 i) (by intro b hb;simp at hb)

theorem grid_control_code (pc:Fin 61) (hpc:pc.val<10 ∨ 50≤pc.val) :
    gridProgram.code pc=gridFallback pc:=by
  have hn:blockCodeAt gridPair pc=none:=by
    apply blockCodeAt_none
    intro i he
    have hv:=congrArg Fin.val he
    change 10+i.val=pc.val at hv
    have hi:i.val<40:=i.isLt
    omega
  change linkedCode gridFallback [gridPair] pc=_
  simp only [linkedCode,hn,Option.getD_none]

theorem grid_code_0:gridProgram.code 0=.natural 24 0 1:=grid_control_code 0 (by decide)
theorem grid_code_1:gridProgram.code 1=.naturalArithmetic .add 3 16 24 10:=grid_control_code 1 (by decide)
theorem grid_code_49:gridProgram.code 49=.jump 50:=
  linkedCode_return gridFallback [] [] gridPair (by intro b hb;simp at hb)
theorem grid_code_50:gridProgram.code 50=.arithmetic .mul 9 2 8 51:=grid_control_code 50 (by decide)
theorem grid_code_51:gridProgram.code 51=.arithmetic .mul 10 3 8 60:=grid_control_code 51 (by decide)
theorem grid_code_60:gridProgram.code 60=.halt 24:=grid_control_code 60 (by decide)

theorem grid_state_ext {s t:MachineState gridProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals) (hm:s.memory=t.memory)
    (hp:s.precision=t.precision) (hb:s.usedBits=t.usedBits) (hs:s.status=t.status) : s=t:=by
  cases s;cases t;simp_all

@[expose] def gridInitialize (s:MachineState gridProgram):MachineState gridProgram:=
  {s with pc:=10,naturals:=Function.update (Function.update s.naturals 24 0) 3 (s.naturals 16)}

theorem grid_initialize_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState gridProgram) (hpc:s.pc=0) (hs:s.status=.running) :
    runFrom gridProgram A tape s 2=gridInitialize s:=by
  apply grid_state_ext
  all_goals simp [runFrom,transition,hpc,hs,grid_code_0,grid_code_1,gridInitialize,naturalOperation]

@[expose] noncomputable def gridFinish (s:MachineState gridProgram) (b:ℕ):MachineState gridProgram:=
  let r9:=Function.update s.reals 9 (roundBits b (realValue (s.reals 2)*realValue (s.reals 8)))
  let r10:=Function.update r9 10 (roundBits b (realValue (s.reals 3)*realValue (s.reals 8)))
  {s with pc:=60,reals:=r10}

theorem grid_finish_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState gridProgram) (b:ℕ)
    (hpc:s.pc=49) (hs:s.status=.running) (hp:s.precision=some b) :
    runFrom gridProgram A tape s 3=gridFinish s b:=by
  apply grid_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,grid_code_49,grid_code_50,grid_code_51,
    gridFinish,realOperation]

end SchurFormal.GridOffsetsVM
