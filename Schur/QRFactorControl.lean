module
public import Schur.QRFactorReflectorCalls
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance factorControlLinked_reals :
    NeZero (linkedProgram factorShape factorConstants factorFallback factorBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩
local instance factorControl_decidable (pc : Fin 1501) : Decidable (FactorControl pc) := by
  unfold FactorControl
  infer_instance

theorem factor_state_ext {s t : MachineState factorProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all
theorem factor_constant_0 : factorProgram.constants 0=0 := rfl
theorem factor_constant_1 : factorProgram.constants 1=1 := rfl

theorem factor_code_0 : factorProgram.code 0=.natural 60 0 1 :=
  factor_control_code 0 (by decide)

theorem factor_code_1 : factorProgram.code 1=.natural 61 1 2 :=
  factor_control_code 1 (by decide)

theorem factor_code_2 : factorProgram.code 2=.natural 62 2 3 :=
  factor_control_code 2 (by decide)

theorem factor_code_3 : factorProgram.code 3=.natural 63 0 4 :=
  factor_control_code 3 (by decide)

theorem factor_code_4 : factorProgram.code 4=.naturalArithmetic .add 56 52 60 5 :=
  factor_control_code 4 (by decide)

theorem factor_code_5 : factorProgram.code 5=.naturalArithmetic .mul 0 48 62 6 :=
  factor_control_code 5 (by decide)

theorem factor_code_6 : factorProgram.code 6=.naturalArithmetic .add 57 56 0 7 :=
  factor_control_code 6 (by decide)

theorem factor_code_7 : factorProgram.code 7=.naturalArithmetic .add 58 57 0 8 :=
  factor_control_code 7 (by decide)

theorem factor_code_8 : factorProgram.code 8=.naturalArithmetic .add 3 48 60 9 :=
  factor_control_code 8 (by decide)

theorem factor_code_9 : factorProgram.code 9=.naturalArithmetic .add 4 48 60 10 :=
  factor_control_code 9 (by decide)

theorem factor_code_10 : factorProgram.code 10=.naturalArithmetic .add 5 49 60 11 :=
  factor_control_code 10 (by decide)

theorem factor_code_11 : factorProgram.code 11=.naturalArithmetic .add 6 50 60 12 :=
  factor_control_code 11 (by decide)

theorem factor_code_12 : factorProgram.code 12=.naturalArithmetic .add 7 48 60 13 :=
  factor_control_code 12 (by decide)

theorem factor_code_13 : factorProgram.code 13=.naturalArithmetic .add 8 48 60 14 :=
  factor_control_code 13 (by decide)

theorem factor_code_14 : factorProgram.code 14=.naturalArithmetic .add 9 60 60 15 :=
  factor_control_code 14 (by decide)

theorem factor_code_15 : factorProgram.code 15=.naturalArithmetic .add 10 60 60 16 :=
  factor_control_code 15 (by decide)

theorem factor_code_16 : factorProgram.code 16=.naturalArithmetic .add 11 60 60 17 :=
  factor_control_code 16 (by decide)

theorem factor_code_17 : factorProgram.code 17=.naturalArithmetic .add 12 60 60 100 :=
  factor_control_code 17 (by decide)

theorem factor_code_141 : factorProgram.code 141=.naturalArithmetic .mul 0 48 48 142 :=
  factor_control_code 141 (by decide)

theorem factor_code_142 : factorProgram.code 142=.naturalArithmetic .mul 3 0 62 143 :=
  factor_control_code 142 (by decide)

theorem factor_code_143 : factorProgram.code 143=.naturalArithmetic .add 4 51 60 144 :=
  factor_control_code 143 (by decide)

theorem factor_code_144 : factorProgram.code 144=.literal 0 0 150 :=
  factor_control_code 144 (by decide)

theorem factor_code_161 : factorProgram.code 161=.naturalArithmetic .add 3 48 60 162 :=
  factor_control_code 161 (by decide)

theorem factor_code_162 : factorProgram.code 162=.naturalArithmetic .add 4 51 60 163 :=
  factor_control_code 162 (by decide)

theorem factor_code_163 : factorProgram.code 163=.naturalArithmetic .add 0 48 61 164 :=
  factor_control_code 163 (by decide)

theorem factor_code_164 : factorProgram.code 164=.naturalArithmetic .mul 5 0 62 165 :=
  factor_control_code 164 (by decide)

theorem factor_code_165 : factorProgram.code 165=.literal 0 1 170 :=
  factor_control_code 165 (by decide)

theorem factor_code_181 : factorProgram.code 181=.naturalArithmetic .add 53 60 60 190 :=
  factor_control_code 181 (by decide)

theorem factor_code_190 : factorProgram.code 190=.naturalLess 53 48 191 1500 :=
  factor_control_code 190 (by decide)

theorem factor_code_191 : factorProgram.code 191=.naturalArithmetic .add 3 48 60 192 :=
  factor_control_code 191 (by decide)

theorem factor_code_192 : factorProgram.code 192=.naturalArithmetic .add 4 61 60 193 :=
  factor_control_code 192 (by decide)

theorem factor_code_193 : factorProgram.code 193=.naturalArithmetic .add 5 50 60 194 :=
  factor_control_code 193 (by decide)

theorem factor_code_194 : factorProgram.code 194=.naturalArithmetic .add 6 56 60 195 :=
  factor_control_code 194 (by decide)

theorem factor_code_195 : factorProgram.code 195=.naturalArithmetic .add 7 48 60 196 :=
  factor_control_code 195 (by decide)

theorem factor_code_196 : factorProgram.code 196=.naturalArithmetic .add 8 61 60 197 :=
  factor_control_code 196 (by decide)

theorem factor_code_197 : factorProgram.code 197=.naturalArithmetic .add 9 60 60 198 :=
  factor_control_code 197 (by decide)

theorem factor_code_198 : factorProgram.code 198=.naturalArithmetic .add 10 53 60 199 :=
  factor_control_code 198 (by decide)

theorem factor_code_199 : factorProgram.code 199=.naturalArithmetic .add 11 60 60 200 :=
  factor_control_code 199 (by decide)

theorem factor_code_200 : factorProgram.code 200=.naturalArithmetic .add 12 60 60 220 :=
  factor_control_code 200 (by decide)

theorem factor_code_261 : factorProgram.code 261=.naturalArithmetic .mul 3 53 62 262 :=
  factor_control_code 261 (by decide)

theorem factor_code_262 : factorProgram.code 262=.naturalArithmetic .add 4 56 60 263 :=
  factor_control_code 262 (by decide)

theorem factor_code_263 : factorProgram.code 263=.literal 0 0 280 :=
  factor_control_code 263 (by decide)

theorem factor_code_291 : factorProgram.code 291=.naturalArithmetic .add 16 48 60 292 :=
  factor_control_code 291 (by decide)

theorem factor_code_292 : factorProgram.code 292=.naturalArithmetic .add 17 56 60 293 :=
  factor_control_code 292 (by decide)

theorem factor_code_293 : factorProgram.code 293=.naturalArithmetic .add 18 57 60 294 :=
  factor_control_code 293 (by decide)

theorem factor_code_294 : factorProgram.code 294=.naturalArithmetic .add 19 53 60 320 :=
  factor_control_code 294 (by decide)

theorem factor_code_571 : factorProgram.code 571=.naturalLess 23 61 572 1490 :=
  factor_control_code 571 (by decide)

theorem factor_code_572 : factorProgram.code 572=.naturalArithmetic .add 54 60 60 573 :=
  factor_control_code 572 (by decide)

theorem factor_code_573 : factorProgram.code 573=.naturalArithmetic .add 55 60 60 574 :=
  factor_control_code 573 (by decide)

theorem factor_code_574 : factorProgram.code 574=.naturalArithmetic .add 59 50 60 600 :=
  factor_control_code 574 (by decide)

theorem factor_code_600 : factorProgram.code 600=.naturalLess 54 48 601 1060 :=
  factor_control_code 600 (by decide)

theorem factor_code_601 : factorProgram.code 601=.naturalArithmetic .add 32 48 60 602 :=
  factor_control_code 601 (by decide)

theorem factor_code_602 : factorProgram.code 602=.naturalArithmetic .add 33 57 60 603 :=
  factor_control_code 602 (by decide)

theorem factor_code_603 : factorProgram.code 603=.naturalArithmetic .mul 0 54 62 604 :=
  factor_control_code 603 (by decide)

theorem factor_code_604 : factorProgram.code 604=.naturalArithmetic .add 34 59 0 605 :=
  factor_control_code 604 (by decide)

theorem factor_code_605 : factorProgram.code 605=.naturalArithmetic .add 35 58 60 650 :=
  factor_control_code 605 (by decide)

theorem factor_code_1051 : factorProgram.code 1051=.naturalArithmetic .add 54 54 61 600 :=
  factor_control_code 1051 (by decide)

theorem factor_code_1060 : factorProgram.code 1060=.naturalLess 55 61 1061 1100 :=
  factor_control_code 1060 (by decide)

theorem factor_code_1061 : factorProgram.code 1061=.naturalArithmetic .add 55 61 60 1062 :=
  factor_control_code 1061 (by decide)

theorem factor_code_1062 : factorProgram.code 1062=.naturalArithmetic .add 54 60 60 1063 :=
  factor_control_code 1062 (by decide)

theorem factor_code_1063 : factorProgram.code 1063=.naturalArithmetic .add 59 51 60 600 :=
  factor_control_code 1063 (by decide)

theorem factor_code_1100 : factorProgram.code 1100=.naturalArithmetic .add 16 48 60 1101 :=
  factor_control_code 1100 (by decide)

theorem factor_code_1101 : factorProgram.code 1101=.naturalArithmetic .add 17 50 60 1102 :=
  factor_control_code 1101 (by decide)

theorem factor_code_1102 : factorProgram.code 1102=.naturalArithmetic .add 18 58 60 1103 :=
  factor_control_code 1102 (by decide)

theorem factor_code_1103 : factorProgram.code 1103=.naturalArithmetic .add 19 53 61 1200 :=
  factor_control_code 1103 (by decide)

theorem factor_code_1351 : factorProgram.code 1351=.naturalArithmetic .add 53 53 61 190 :=
  factor_control_code 1351 (by decide)

theorem factor_code_1490 : factorProgram.code 1490=.natural 63 1 1500 :=
  factor_control_code 1490 (by decide)

theorem factor_code_1500 : factorProgram.code 1500=.halt 0 :=
  factor_control_code 1500 (by decide)

theorem factor_code_140 : factorProgram.code 140=.jump 141 :=
  factor_return_code [] [factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorInputCopy rfl
theorem factor_code_160 : factorProgram.code 160=.jump 161 :=
  factor_return_code [factorInputCopy] [factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorZeroIdentity rfl
theorem factor_code_180 : factorProgram.code 180=.jump 181 :=
  factor_return_code [factorInputCopy,factorZeroIdentity] [factorColumnCopy,factorTailZero,factorUnit,factorApply,factorMask] factorIdentityDiagonal rfl
theorem factor_code_260 : factorProgram.code 260=.jump 261 :=
  factor_return_code [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal] [factorTailZero,factorUnit,factorApply,factorMask] factorColumnCopy rfl
theorem factor_code_290 : factorProgram.code 290=.jump 291 :=
  factor_return_code [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy] [factorUnit,factorApply,factorMask] factorTailZero rfl
theorem factor_code_570 : factorProgram.code 570=.jump 571 :=
  factor_return_code [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero] [factorApply,factorMask] factorUnit rfl
theorem factor_code_1050 : factorProgram.code 1050=.jump 1051 :=
  factor_return_code [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit] [factorMask] factorApply rfl
theorem factor_code_1350 : factorProgram.code 1350=.jump 1351 :=
  factor_return_code [factorInputCopy,factorZeroIdentity,factorIdentityDiagonal,factorColumnCopy,factorTailZero,factorUnit,factorApply] [] factorMask rfl

@[expose] def factorWBase (width scratch : ℕ) := scratch+2*width
@[expose] def factorApplyWork (width scratch : ℕ) := scratch+4*width

structure FactorContext (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 48=width
  inputBase : s.naturals 49=input
  rBase : s.naturals 50=rbase
  uBase : s.naturals 51=ubase
  scratchBase : s.naturals 52=scratch
  xBase : s.naturals 56=scratch
  wBase : s.naturals 57=factorWBase width scratch
  workBase : s.naturals 58=factorApplyWork width scratch
  zero : s.naturals 60=0
  one : s.naturals 61=1
  two : s.naturals 62=2
  flag : s.naturals 63=0

theorem factor_context_call (s q : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) (hf : FactorCallFrame s q) :
    FactorContext q b width input rbase ubase scratch :=
  ⟨hf.status,hf.precision.trans h.precision,
    (hf.naturals 48 (by decide)).trans h.order,
    (hf.naturals 49 (by decide)).trans h.inputBase,
    (hf.naturals 50 (by decide)).trans h.rBase,
    (hf.naturals 51 (by decide)).trans h.uBase,
    (hf.naturals 52 (by decide)).trans h.scratchBase,
    (hf.naturals 56 (by decide)).trans h.xBase,
    (hf.naturals 57 (by decide)).trans h.wBase,
    (hf.naturals 58 (by decide)).trans h.workBase,
    (hf.naturals 60 (by decide)).trans h.zero,
    (hf.naturals 61 (by decide)).trans h.one,
    (hf.naturals 62 (by decide)).trans h.two,
    (hf.naturals 63 (by decide)).trans h.flag⟩

end SchurFormal.QRFactorVM
