module
public import Schur.InverseSolveProgram
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance solveControlLinked_reals :
    NeZero (linkedProgram solveShape solveConstants solveFallback solveBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩
local instance solveControl_decidable (pc : Fin 301) : Decidable (SolveControl pc) := by
  unfold SolveControl
  infer_instance

theorem solve_state_ext {s t : MachineState solveProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

theorem solve_code_0 : solveProgram.code 0=.natural 40 0 1 :=
  solve_control_code 0 (by decide)

theorem solve_code_1 : solveProgram.code 1=.natural 41 1 2 :=
  solve_control_code 1 (by decide)

theorem solve_code_2 : solveProgram.code 2=.natural 42 2 3 :=
  solve_control_code 2 (by decide)

theorem solve_code_3 : solveProgram.code 3=.natural 47 0 4 :=
  solve_control_code 3 (by decide)

theorem solve_code_4 : solveProgram.code 4=.naturalArithmetic .add 36 40 40 5 :=
  solve_control_code 4 (by decide)

theorem solve_code_5 : solveProgram.code 5=.naturalLess 36 32 6 300 :=
  solve_control_code 5 (by decide)

theorem solve_code_6 : solveProgram.code 6=.naturalArithmetic .add 37 32 40 7 :=
  solve_control_code 6 (by decide)

theorem solve_code_7 : solveProgram.code 7=.naturalLess 40 37 8 260 :=
  solve_control_code 7 (by decide)

theorem solve_code_8 : solveProgram.code 8=.naturalArithmetic .sub 38 37 41 9 :=
  solve_control_code 8 (by decide)

theorem solve_code_9 : solveProgram.code 9=.naturalArithmetic .add 39 38 41 10 :=
  solve_control_code 9 (by decide)

theorem solve_code_10 : solveProgram.code 10=.naturalArithmetic .mul 46 38 32 11 :=
  solve_control_code 10 (by decide)

theorem solve_code_11 : solveProgram.code 11=.naturalArithmetic .add 46 46 36 12 :=
  solve_control_code 11 (by decide)

theorem solve_code_12 : solveProgram.code 12=.naturalArithmetic .mul 46 46 42 13 :=
  solve_control_code 12 (by decide)

theorem solve_code_13 : solveProgram.code 13=.naturalArithmetic .add 43 34 46 14 :=
  solve_control_code 13 (by decide)

theorem solve_code_14 : solveProgram.code 14=.load 16 43 15 :=
  solve_control_code 14 (by decide)

theorem solve_code_15 : solveProgram.code 15=.naturalArithmetic .add 43 43 41 16 :=
  solve_control_code 15 (by decide)

theorem solve_code_16 : solveProgram.code 16=.load 17 43 30 :=
  solve_control_code 16 (by decide)

theorem solve_code_30 : solveProgram.code 30=.naturalLess 39 32 31 100 :=
  solve_control_code 30 (by decide)

theorem solve_code_31 : solveProgram.code 31=.naturalArithmetic .mul 46 32 38 32 :=
  solve_control_code 31 (by decide)

theorem solve_code_32 : solveProgram.code 32=.naturalArithmetic .add 46 46 39 33 :=
  solve_control_code 32 (by decide)

theorem solve_code_33 : solveProgram.code 33=.naturalArithmetic .mul 46 46 42 34 :=
  solve_control_code 33 (by decide)

theorem solve_code_34 : solveProgram.code 34=.naturalArithmetic .add 43 33 46 35 :=
  solve_control_code 34 (by decide)

theorem solve_code_35 : solveProgram.code 35=.load 0 43 36 :=
  solve_control_code 35 (by decide)

theorem solve_code_36 : solveProgram.code 36=.naturalArithmetic .add 43 43 41 37 :=
  solve_control_code 36 (by decide)

theorem solve_code_37 : solveProgram.code 37=.load 1 43 38 :=
  solve_control_code 37 (by decide)

theorem solve_code_38 : solveProgram.code 38=.naturalArithmetic .mul 46 32 39 39 :=
  solve_control_code 38 (by decide)

theorem solve_code_39 : solveProgram.code 39=.naturalArithmetic .add 46 46 36 40 :=
  solve_control_code 39 (by decide)

theorem solve_code_40 : solveProgram.code 40=.naturalArithmetic .mul 46 46 42 41 :=
  solve_control_code 40 (by decide)

theorem solve_code_41 : solveProgram.code 41=.naturalArithmetic .add 44 35 46 42 :=
  solve_control_code 41 (by decide)

theorem solve_code_42 : solveProgram.code 42=.load 2 44 43 :=
  solve_control_code 42 (by decide)

theorem solve_code_43 : solveProgram.code 43=.naturalArithmetic .add 44 44 41 44 :=
  solve_control_code 43 (by decide)

theorem solve_code_44 : solveProgram.code 44=.load 3 44 45 :=
  solve_control_code 44 (by decide)

theorem solve_code_45 : solveProgram.code 45=.arithmetic .mul 4 0 2 46 :=
  solve_control_code 45 (by decide)

theorem solve_code_46 : solveProgram.code 46=.arithmetic .mul 5 1 3 47 :=
  solve_control_code 46 (by decide)

theorem solve_code_47 : solveProgram.code 47=.arithmetic .mul 6 0 3 48 :=
  solve_control_code 47 (by decide)

theorem solve_code_48 : solveProgram.code 48=.arithmetic .mul 7 1 2 49 :=
  solve_control_code 48 (by decide)

theorem solve_code_49 : solveProgram.code 49=.arithmetic .sub 8 4 5 50 :=
  solve_control_code 49 (by decide)

theorem solve_code_50 : solveProgram.code 50=.arithmetic .add 9 6 7 51 :=
  solve_control_code 50 (by decide)

theorem solve_code_51 : solveProgram.code 51=.arithmetic .sub 16 16 8 52 :=
  solve_control_code 51 (by decide)

theorem solve_code_52 : solveProgram.code 52=.arithmetic .sub 17 17 9 53 :=
  solve_control_code 52 (by decide)

theorem solve_code_53 : solveProgram.code 53=.naturalArithmetic .add 39 39 41 30 :=
  solve_control_code 53 (by decide)

theorem solve_code_100 : solveProgram.code 100=.copy 0 16 101 :=
  solve_control_code 100 (by decide)

theorem solve_code_101 : solveProgram.code 101=.copy 1 17 102 :=
  solve_control_code 101 (by decide)

theorem solve_code_102 : solveProgram.code 102=.naturalArithmetic .mul 46 32 38 103 :=
  solve_control_code 102 (by decide)

theorem solve_code_103 : solveProgram.code 103=.naturalArithmetic .add 46 46 38 104 :=
  solve_control_code 103 (by decide)

theorem solve_code_104 : solveProgram.code 104=.naturalArithmetic .mul 46 46 42 105 :=
  solve_control_code 104 (by decide)

theorem solve_code_105 : solveProgram.code 105=.naturalArithmetic .add 43 33 46 106 :=
  solve_control_code 105 (by decide)

theorem solve_code_106 : solveProgram.code 106=.load 2 43 107 :=
  solve_control_code 106 (by decide)

theorem solve_code_107 : solveProgram.code 107=.naturalArithmetic .add 43 43 41 108 :=
  solve_control_code 107 (by decide)

theorem solve_code_108 : solveProgram.code 108=.load 3 43 200 :=
  solve_control_code 108 (by decide)

theorem solve_code_222 : solveProgram.code 222=.naturalLess 3 41 223 290 :=
  solve_control_code 222 (by decide)

theorem solve_code_223 : solveProgram.code 223=.naturalArithmetic .mul 46 32 38 224 :=
  solve_control_code 223 (by decide)

theorem solve_code_224 : solveProgram.code 224=.naturalArithmetic .add 46 46 36 225 :=
  solve_control_code 224 (by decide)

theorem solve_code_225 : solveProgram.code 225=.naturalArithmetic .mul 46 46 42 226 :=
  solve_control_code 225 (by decide)

theorem solve_code_226 : solveProgram.code 226=.naturalArithmetic .add 45 35 46 227 :=
  solve_control_code 226 (by decide)

theorem solve_code_227 : solveProgram.code 227=.store 45 13 228 :=
  solve_control_code 227 (by decide)

theorem solve_code_228 : solveProgram.code 228=.naturalArithmetic .add 45 45 41 229 :=
  solve_control_code 228 (by decide)

theorem solve_code_229 : solveProgram.code 229=.store 45 14 230 :=
  solve_control_code 229 (by decide)

theorem solve_code_230 : solveProgram.code 230=.naturalArithmetic .add 37 38 40 7 :=
  solve_control_code 230 (by decide)

theorem solve_code_260 : solveProgram.code 260=.naturalArithmetic .add 36 36 41 5 :=
  solve_control_code 260 (by decide)

theorem solve_code_290 : solveProgram.code 290=.natural 47 1 300 :=
  solve_control_code 290 (by decide)

theorem solve_code_300 : solveProgram.code 300=.halt 0 :=
  solve_control_code 300 (by decide)

theorem solve_code_221 : solveProgram.code 221=.jump 222 := solve_division_return_code

structure SolveContext (s : MachineState solveProgram) (b width rbase ubase xbase : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 32=width
  rBase : s.naturals 33=rbase
  uBase : s.naturals 34=ubase
  xBase : s.naturals 35=xbase
  zero : s.naturals 40=0
  one : s.naturals 41=1
  two : s.naturals 42=2
  flag : s.naturals 47=0

structure SolveInnerReady (s : MachineState solveProgram) (b width rbase ubase xbase i j k : ℕ) : Prop where
  context : SolveContext s b width rbase ubase xbase
  pc : s.pc=30
  row : s.naturals 38=i
  column : s.naturals 36=j
  innerIndex : s.naturals 39=k

end SchurFormal.InverseSolveVM
