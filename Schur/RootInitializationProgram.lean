module
public import Schur.FiniteBlockExecution
public import Schur.StructuralLoopCallBounds
public import Schur.GridRootExact
public import Schur.CellSubdivision
public section
namespace SchurFormal.RootInitializationVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/- Native32..35 contain order, basis base, marker base and cell base.
Real4 and5 contain the two sampled grid offsets. -/
@[expose] def rootShape:ProgramShape:=⟨8,61,99,3⟩
instance rootShape_reals:NeZero rootShape.realRegisters:=⟨by decide⟩
instance rootShape_literals:NeZero rootShape.literals:=⟨by decide⟩
@[expose] def rootConstants (i:Fin 3):ℚ:=if i=0 then 0 else if i=1 then 1 else 4
@[expose] def rootDiagonal:FiniteBlock rootShape where
  source:=StridedFillVM.stridedFillProgram
  reals:=labelOffset 0 (by decide)
  naturals:=labelOffset 0 (by decide)
  labels:=labelOffset 40 (by decide)
  literals:=labelOffset 0 (by decide)
  returnLabel:=10
  returnBase:=4
  returnCode:=rfl
  continuation:=10
@[expose] def rootFallback (pc:Fin 100):ShapeCode rootShape:=
  match pc.val with
  | 0=>.natural 40 0 1
  | 1=>.natural 41 1 2
  | 2=>.natural 42 2 3
  | 3=>.literal 0 1 4
  | 4=>.naturalArithmetic .add 3 32 40 5
  | 5=>.naturalArithmetic .add 4 33 40 6
  | 6=>.naturalArithmetic .add 44 32 41 7
  | 7=>.naturalArithmetic .mul 5 44 42 40
  | 10=>.naturalArithmetic .add 45 34 40 11
  | 11=>.store 45 0 12
  | 12=>.literal 1 2 13
  | 13=>.arithmetic .sub 2 4 1 14
  | 14=>.naturalArithmetic .add 45 35 40 15
  | 15=>.store 45 2 16
  | 16=>.naturalArithmetic .add 45 45 41 17
  | 17=>.arithmetic .add 2 4 1 18
  | 18=>.store 45 2 19
  | 19=>.naturalArithmetic .add 45 45 41 20
  | 20=>.arithmetic .sub 2 5 1 21
  | 21=>.store 45 2 22
  | 22=>.naturalArithmetic .add 45 45 41 23
  | 23=>.arithmetic .add 2 5 1 24
  | 24=>.store 45 2 25
  | 25=>.jump 99
  | _=>.halt 35
@[expose] def rootProgram:Program:=linkedProgram rootShape rootConstants rootFallback [rootDiagonal]
instance rootProgram_reals:NeZero rootProgram.realRegisters:=⟨by decide⟩
instance rootProgram_literals:NeZero rootProgram.literals:=⟨by decide⟩

@[expose] def rootDiagonalEmbedding:SubroutineEmbedding StridedFillVM.stridedFillProgram rootProgram:=by
  exact @finiteBlockEmbedding rootShape rootConstants rootFallback [] [] rootDiagonal
    (by intro i;fin_cases i <;> rfl) (by simp)

@[expose] def RootControl (pc:Fin 100):Prop:=pc.val<40 ∨ 50<pc.val
local instance (pc:Fin 100):Decidable (RootControl pc):=by unfold RootControl;infer_instance
theorem root_control_code (pc:Fin 100) (h:RootControl pc):rootProgram.code pc=rootFallback pc:=by
  have hn:blockCodeAt rootDiagonal pc=none:=by
    apply blockCodeAt_none
    intro i he
    have he':40+i.val=pc.val:=congrArg Fin.val he
    have hi:i.val<11:=i.isLt
    unfold RootControl at h
    omega
  change linkedCode rootFallback [rootDiagonal] pc=rootFallback pc
  simp only [linkedCode,hn,Option.getD_none]
theorem root_code_50:rootProgram.code 50=.jump 10:=by
  exact linkedCode_return rootFallback [] [] rootDiagonal (by simp)
theorem root_code_99:rootProgram.code 99=.halt 35:=root_control_code 99 (by decide)
theorem root_constant_one:rootProgram.constants 1=1:=rfl
theorem root_constant_four:rootProgram.constants 2=4:=rfl

theorem root_state_ext {s t:MachineState rootProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision) (hb:s.usedBits=t.usedBits)
    (hs:s.status=t.status):s=t:=by cases s;cases t;simp_all

end SchurFormal.RootInitializationVM
