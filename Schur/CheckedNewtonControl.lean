module
public import Schur.CheckedNewtonCalls
public import Schur.CheckedNewtonReturns
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

instance : NeZero newtonProgram.literals := ⟨by change (3:ℕ)≠0;decide⟩

@[simp] theorem newton_code_0 : newtonProgram.code 0=.natural 104 0 1 := by
  rw [newton_program_control 0 (by decide)]
  rfl

@[simp] theorem newton_code_1 : newtonProgram.code 1=.natural 105 1 2 := by
  rw [newton_program_control 1 (by decide)]
  rfl

@[simp] theorem newton_code_2 : newtonProgram.code 2=.natural 106 2 3 := by
  rw [newton_program_control 2 (by decide)]
  rfl

@[simp] theorem newton_code_3 : newtonProgram.code 3=.natural 103 0 4 := by
  rw [newton_program_control 3 (by decide)]
  rfl

@[simp] theorem newton_code_4 : newtonProgram.code 4=.natural 108 0 5 := by
  rw [newton_program_control 4 (by decide)]
  rfl

@[simp] theorem newton_code_5 : newtonProgram.code 5=.naturalArithmetic .mul 107 96 96 6 := by
  rw [newton_program_control 5 (by decide)]
  rfl

@[simp] theorem newton_code_6 : newtonProgram.code 6=.naturalArithmetic .mul 107 107 106 7 := by
  rw [newton_program_control 6 (by decide)]
  rfl

@[simp] theorem newton_code_7 : newtonProgram.code 7=.literal 34 2 8 := by
  rw [newton_program_control 7 (by decide)]
  rfl

@[simp] theorem newton_code_8 : newtonProgram.code 8=.naturalArithmetic .add 3 107 104 9 := by
  rw [newton_program_control 8 (by decide)]
  rfl

@[simp] theorem newton_code_9 : newtonProgram.code 9=.naturalArithmetic .add 4 97 104 10 := by
  rw [newton_program_control 9 (by decide)]
  rfl

@[simp] theorem newton_code_10 : newtonProgram.code 10=.copy 0 32 11 := by
  rw [newton_program_control 10 (by decide)]
  rfl

@[simp] theorem newton_code_11 : newtonProgram.code 11=.copy 1 33 12 := by
  rw [newton_program_control 11 (by decide)]
  rfl

@[simp] theorem newton_code_12 : newtonProgram.code 12=.jump 100 := by
  rw [newton_program_control 12 (by decide)]
  rfl

@[simp] theorem newton_code_13 : newtonProgram.code 13=.naturalEqual 9 104 14 90 := by
  rw [newton_program_control 13 (by decide)]
  rfl

@[simp] theorem newton_code_14 : newtonProgram.code 14=.naturalLess 103 102 15 2499 := by
  rw [newton_program_control 14 (by decide)]
  rfl

@[simp] theorem newton_code_15 : newtonProgram.code 15=.naturalArithmetic .add 64 96 104 16 := by
  rw [newton_program_control 15 (by decide)]
  rfl

@[simp] theorem newton_code_16 : newtonProgram.code 16=.naturalArithmetic .add 65 97 104 17 := by
  rw [newton_program_control 16 (by decide)]
  rfl

@[simp] theorem newton_code_17 : newtonProgram.code 17=.naturalArithmetic .add 66 98 104 18 := by
  rw [newton_program_control 17 (by decide)]
  rfl

@[simp] theorem newton_code_18 : newtonProgram.code 18=.naturalArithmetic .add 67 99 104 19 := by
  rw [newton_program_control 18 (by decide)]
  rfl

@[simp] theorem newton_code_19 : newtonProgram.code 19=.naturalArithmetic .add 68 100 104 20 := by
  rw [newton_program_control 19 (by decide)]
  rfl

@[simp] theorem newton_code_20 : newtonProgram.code 20=.naturalArithmetic .add 69 101 104 21 := by
  rw [newton_program_control 20 (by decide)]
  rfl

@[simp] theorem newton_code_21 : newtonProgram.code 21=.jump 200 := by
  rw [newton_program_control 21 (by decide)]
  rfl

@[simp] theorem newton_code_22 : newtonProgram.code 22=.naturalEqual 79 104 23 90 := by
  rw [newton_program_control 22 (by decide)]
  rfl

@[simp] theorem newton_code_23 : newtonProgram.code 23=.naturalArithmetic .add 3 107 104 24 := by
  rw [newton_program_control 23 (by decide)]
  rfl

@[simp] theorem newton_code_24 : newtonProgram.code 24=.naturalArithmetic .add 4 99 104 25 := by
  rw [newton_program_control 24 (by decide)]
  rfl

@[simp] theorem newton_code_25 : newtonProgram.code 25=.copy 0 32 26 := by
  rw [newton_program_control 25 (by decide)]
  rfl

@[simp] theorem newton_code_26 : newtonProgram.code 26=.copy 1 33 27 := by
  rw [newton_program_control 26 (by decide)]
  rfl

@[simp] theorem newton_code_27 : newtonProgram.code 27=.jump 120 := by
  rw [newton_program_control 27 (by decide)]
  rfl

@[simp] theorem newton_code_28 : newtonProgram.code 28=.naturalEqual 9 104 29 90 := by
  rw [newton_program_control 28 (by decide)]
  rfl

@[simp] theorem newton_code_29 : newtonProgram.code 29=.naturalArithmetic .add 3 107 104 30 := by
  rw [newton_program_control 29 (by decide)]
  rfl

@[simp] theorem newton_code_30 : newtonProgram.code 30=.naturalArithmetic .add 4 98 104 31 := by
  rw [newton_program_control 30 (by decide)]
  rfl

@[simp] theorem newton_code_31 : newtonProgram.code 31=.copy 0 32 32 := by
  rw [newton_program_control 31 (by decide)]
  rfl

@[simp] theorem newton_code_32 : newtonProgram.code 32=.copy 1 33 33 := by
  rw [newton_program_control 32 (by decide)]
  rfl

@[simp] theorem newton_code_33 : newtonProgram.code 33=.jump 140 := by
  rw [newton_program_control 33 (by decide)]
  rfl

@[simp] theorem newton_code_34 : newtonProgram.code 34=.naturalEqual 9 104 35 90 := by
  rw [newton_program_control 34 (by decide)]
  rfl

@[simp] theorem newton_code_35 : newtonProgram.code 35=.naturalArithmetic .add 3 107 104 36 := by
  rw [newton_program_control 35 (by decide)]
  rfl

@[simp] theorem newton_code_36 : newtonProgram.code 36=.naturalArithmetic .add 4 100 104 37 := by
  rw [newton_program_control 36 (by decide)]
  rfl

@[simp] theorem newton_code_37 : newtonProgram.code 37=.copy 0 32 38 := by
  rw [newton_program_control 37 (by decide)]
  rfl

@[simp] theorem newton_code_38 : newtonProgram.code 38=.copy 1 33 39 := by
  rw [newton_program_control 38 (by decide)]
  rfl

@[simp] theorem newton_code_39 : newtonProgram.code 39=.jump 160 := by
  rw [newton_program_control 39 (by decide)]
  rfl

@[simp] theorem newton_code_40 : newtonProgram.code 40=.naturalEqual 9 104 41 90 := by
  rw [newton_program_control 40 (by decide)]
  rfl

@[simp] theorem newton_code_41 : newtonProgram.code 41=.naturalArithmetic .add 3 107 104 42 := by
  rw [newton_program_control 41 (by decide)]
  rfl

@[simp] theorem newton_code_42 : newtonProgram.code 42=.naturalArithmetic .add 4 97 104 43 := by
  rw [newton_program_control 42 (by decide)]
  rfl

@[simp] theorem newton_code_43 : newtonProgram.code 43=.naturalArithmetic .add 5 100 104 44 := by
  rw [newton_program_control 43 (by decide)]
  rfl

@[simp] theorem newton_code_44 : newtonProgram.code 44=.naturalArithmetic .add 6 97 104 45 := by
  rw [newton_program_control 44 (by decide)]
  rfl

@[simp] theorem newton_code_45 : newtonProgram.code 45=.jump 2400 := by
  rw [newton_program_control 45 (by decide)]
  rfl

@[simp] theorem newton_code_46 : newtonProgram.code 46=.naturalArithmetic .add 3 107 104 47 := by
  rw [newton_program_control 46 (by decide)]
  rfl

@[simp] theorem newton_code_47 : newtonProgram.code 47=.naturalArithmetic .add 4 97 104 48 := by
  rw [newton_program_control 47 (by decide)]
  rfl

@[simp] theorem newton_code_48 : newtonProgram.code 48=.naturalArithmetic .add 5 104 104 49 := by
  rw [newton_program_control 48 (by decide)]
  rfl

@[simp] theorem newton_code_49 : newtonProgram.code 49=.naturalArithmetic .add 6 97 104 50 := by
  rw [newton_program_control 49 (by decide)]
  rfl

@[simp] theorem newton_code_50 : newtonProgram.code 50=.copy 1 34 51 := by
  rw [newton_program_control 50 (by decide)]
  rfl

@[simp] theorem newton_code_51 : newtonProgram.code 51=.jump 2430 := by
  rw [newton_program_control 51 (by decide)]
  rfl

@[simp] theorem newton_code_52 : newtonProgram.code 52=.naturalArithmetic .add 3 107 104 53 := by
  rw [newton_program_control 52 (by decide)]
  rfl

@[simp] theorem newton_code_53 : newtonProgram.code 53=.naturalArithmetic .add 4 97 104 54 := by
  rw [newton_program_control 53 (by decide)]
  rfl

@[simp] theorem newton_code_54 : newtonProgram.code 54=.copy 0 32 55 := by
  rw [newton_program_control 54 (by decide)]
  rfl

@[simp] theorem newton_code_55 : newtonProgram.code 55=.copy 1 33 56 := by
  rw [newton_program_control 55 (by decide)]
  rfl

@[simp] theorem newton_code_56 : newtonProgram.code 56=.jump 180 := by
  rw [newton_program_control 56 (by decide)]
  rfl

@[simp] theorem newton_code_57 : newtonProgram.code 57=.naturalEqual 9 104 58 90 := by
  rw [newton_program_control 57 (by decide)]
  rfl

@[simp] theorem newton_code_58 : newtonProgram.code 58=.naturalArithmetic .add 103 103 105 14 := by
  rw [newton_program_control 58 (by decide)]
  rfl

@[simp] theorem newton_code_90 : newtonProgram.code 90=.natural 108 1 2499 := by
  rw [newton_program_control 90 (by decide)]
  rfl

structure NewtonContext (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 96=m
  yBase : s.naturals 97=ybase
  rBase : s.naturals 98=rbase
  uBase : s.naturals 99=ubase
  xBase : s.naturals 100=xbase
  scratchBase : s.naturals 101=scratch
  count : s.naturals 102=N
  zero : s.naturals 104=0
  one : s.naturals 105=1
  two : s.naturals 106=2
  entries : s.naturals 107=2*m*m
  flag : s.naturals 108=0
  lower : realValue (s.reals 32)=-(R^100/4)
  upper : realValue (s.reals 33)=R^100/4
  half : realValue (s.reals 34)=1/2

structure NewtonReady (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ) : Prop where
  context : NewtonContext s b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant s
  pc : s.pc=14
  iteration : s.naturals 103=j

theorem context_call (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) (frame : NewtonCallFrame s t) :
    NewtonContext t b m ybase rbase ubase xbase scratch N R := by
  constructor
  · exact frame.status
  · exact frame.precision.trans h.precision
  · exact (frame.naturals 96 (by decide)).trans h.order
  · exact (frame.naturals 97 (by decide)).trans h.yBase
  · exact (frame.naturals 98 (by decide)).trans h.rBase
  · exact (frame.naturals 99 (by decide)).trans h.uBase
  · exact (frame.naturals 100 (by decide)).trans h.xBase
  · exact (frame.naturals 101 (by decide)).trans h.scratchBase
  · exact (frame.naturals 102 (by decide)).trans h.count
  · exact (frame.naturals 104 (by decide)).trans h.zero
  · exact (frame.naturals 105 (by decide)).trans h.one
  · exact (frame.naturals 106 (by decide)).trans h.two
  · exact (frame.naturals 107 (by decide)).trans h.entries
  · exact (frame.naturals 108 (by decide)).trans h.flag
  · exact (congrArg realValue (frame.reals 32 (by decide))).trans h.lower
  · exact (congrArg realValue (frame.reals 33 (by decide))).trans h.upper
  · exact (congrArg realValue (frame.reals 34 (by decide))).trans h.half

#print axioms context_call
end SchurFormal.CheckedNewtonVM
