module

public import Schur.QRUnitCalls

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitControlLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

local instance unitControl_decidable (pc : Fin 251) : Decidable (UnitControl pc) := by
  unfold UnitControl
  infer_instance

theorem unit_constant_0 : unitProgram.constants 0=0 := rfl

theorem unit_constant_1 : unitProgram.constants 1=1 := rfl

theorem unit_state_ext {s t : MachineState unitProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

theorem unit_code_0 : unitProgram.code 0=.natural 20 0 1 :=
  unit_control_code 0 (by decide)

theorem unit_code_1 : unitProgram.code 1=.natural 21 1 2 :=
  unit_control_code 1 (by decide)

theorem unit_code_2 : unitProgram.code 2=.natural 22 2 3 :=
  unit_control_code 2 (by decide)

theorem unit_code_3 : unitProgram.code 3=.natural 23 0 4 :=
  unit_control_code 3 (by decide)

theorem unit_code_4 : unitProgram.code 4=.literal 21 0 5 :=
  unit_control_code 4 (by decide)

theorem unit_code_5 : unitProgram.code 5=.naturalArithmetic .add 3 16 20 6 :=
  unit_control_code 5 (by decide)

theorem unit_code_6 : unitProgram.code 6=.naturalArithmetic .add 4 17 20 20 :=
  unit_control_code 6 (by decide)

theorem unit_code_37 : unitProgram.code 37=.copy 16 6 38 :=
  unit_control_code 37 (by decide)

theorem unit_code_38 : unitProgram.code 38=.naturalArithmetic .mul 24 19 22 39 :=
  unit_control_code 38 (by decide)

theorem unit_code_39 : unitProgram.code 39=.naturalArithmetic .add 24 17 24 40 :=
  unit_control_code 39 (by decide)

theorem unit_code_40 : unitProgram.code 40=.load 17 24 41 :=
  unit_control_code 40 (by decide)

theorem unit_code_41 : unitProgram.code 41=.naturalArithmetic .add 24 24 21 42 :=
  unit_control_code 41 (by decide)

theorem unit_code_42 : unitProgram.code 42=.load 18 24 43 :=
  unit_control_code 42 (by decide)

theorem unit_code_43 : unitProgram.code 43=.equal 16 21 70 44 :=
  unit_control_code 43 (by decide)

theorem unit_code_44 : unitProgram.code 44=.copy 0 17 45 :=
  unit_control_code 44 (by decide)

theorem unit_code_45 : unitProgram.code 45=.copy 1 18 50 :=
  unit_control_code 45 (by decide)

theorem unit_code_62 : unitProgram.code 62=.copy 19 8 63 :=
  unit_control_code 62 (by decide)

theorem unit_code_63 : unitProgram.code 63=.copy 20 9 70 :=
  unit_control_code 63 (by decide)

theorem unit_code_70 : unitProgram.code 70=.copy 0 21 71 :=
  unit_control_code 70 (by decide)

theorem unit_code_71 : unitProgram.code 71=.copy 1 21 72 :=
  unit_control_code 71 (by decide)

theorem unit_code_72 : unitProgram.code 72=.naturalArithmetic .add 3 16 20 73 :=
  unit_control_code 72 (by decide)

theorem unit_code_73 : unitProgram.code 73=.naturalArithmetic .add 4 17 20 74 :=
  unit_control_code 73 (by decide)

theorem unit_code_74 : unitProgram.code 74=.naturalArithmetic .add 5 22 20 75 :=
  unit_control_code 74 (by decide)

theorem unit_code_75 : unitProgram.code 75=.naturalArithmetic .add 6 17 20 76 :=
  unit_control_code 75 (by decide)

theorem unit_code_76 : unitProgram.code 76=.naturalArithmetic .add 7 22 20 77 :=
  unit_control_code 76 (by decide)

theorem unit_code_77 : unitProgram.code 77=.naturalArithmetic .add 8 18 20 78 :=
  unit_control_code 77 (by decide)

theorem unit_code_78 : unitProgram.code 78=.naturalArithmetic .add 9 22 20 80 :=
  unit_control_code 78 (by decide)

theorem unit_code_121 : unitProgram.code 121=.equal 16 21 250 122 :=
  unit_control_code 121 (by decide)

theorem unit_code_122 : unitProgram.code 122=.copy 0 17 123 :=
  unit_control_code 122 (by decide)

theorem unit_code_123 : unitProgram.code 123=.copy 1 18 124 :=
  unit_control_code 123 (by decide)

theorem unit_code_124 : unitProgram.code 124=.copy 2 19 125 :=
  unit_control_code 124 (by decide)

theorem unit_code_125 : unitProgram.code 125=.copy 3 20 126 :=
  unit_control_code 125 (by decide)

theorem unit_code_126 : unitProgram.code 126=.copy 4 16 140 :=
  unit_control_code 126 (by decide)

theorem unit_code_145 : unitProgram.code 145=.naturalArithmetic .mul 24 19 22 146 :=
  unit_control_code 145 (by decide)

theorem unit_code_146 : unitProgram.code 146=.naturalArithmetic .add 24 18 24 147 :=
  unit_control_code 146 (by decide)

theorem unit_code_147 : unitProgram.code 147=.store 24 7 148 :=
  unit_control_code 147 (by decide)

theorem unit_code_148 : unitProgram.code 148=.naturalArithmetic .add 24 24 21 149 :=
  unit_control_code 148 (by decide)

theorem unit_code_149 : unitProgram.code 149=.store 24 8 150 :=
  unit_control_code 149 (by decide)

theorem unit_code_150 : unitProgram.code 150=.naturalArithmetic .add 3 16 20 151 :=
  unit_control_code 150 (by decide)

theorem unit_code_151 : unitProgram.code 151=.naturalArithmetic .add 4 18 20 160 :=
  unit_control_code 151 (by decide)

theorem unit_code_177 : unitProgram.code 177=.copy 2 6 178 :=
  unit_control_code 177 (by decide)

theorem unit_code_178 : unitProgram.code 178=.naturalArithmetic .add 3 16 20 179 :=
  unit_control_code 178 (by decide)

theorem unit_code_179 : unitProgram.code 179=.naturalArithmetic .add 4 18 20 180 :=
  unit_control_code 179 (by decide)

theorem unit_code_180 : unitProgram.code 180=.naturalArithmetic .add 5 18 20 190 :=
  unit_control_code 180 (by decide)

theorem unit_code_214 : unitProgram.code 214=.naturalArithmetic .add 23 9 20 250 :=
  unit_control_code 214 (by decide)

theorem unit_code_250 : unitProgram.code 250=.halt 0 :=
  unit_control_code 250 (by decide)

theorem unit_code_36 : unitProgram.code 36=.jump 37 :=
  unit_return_code [] [unitPhase,unitCopy,unitLeading,unitNormV,unitNormalize] unitNormX rfl

theorem unit_code_61 : unitProgram.code 61=.jump 62 :=
  unit_return_code [unitNormX] [unitCopy,unitLeading,unitNormV,unitNormalize] unitPhase rfl

theorem unit_code_120 : unitProgram.code 120=.jump 121 :=
  unit_return_code [unitNormX,unitPhase] [unitLeading,unitNormV,unitNormalize] unitCopy rfl

theorem unit_code_144 : unitProgram.code 144=.jump 145 :=
  unit_return_code [unitNormX,unitPhase,unitCopy] [unitNormV,unitNormalize] unitLeading rfl

theorem unit_code_176 : unitProgram.code 176=.jump 177 :=
  unit_return_code [unitNormX,unitPhase,unitCopy,unitLeading] [unitNormalize] unitNormV rfl

theorem unit_code_213 : unitProgram.code 213=.jump 214 :=
  unit_return_code [unitNormX,unitPhase,unitCopy,unitLeading,unitNormV] [] unitNormalize rfl


structure UnitContext (s : MachineState unitProgram) (b width src dst k : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  width : s.naturals 16=width
  src : s.naturals 17=src
  dst : s.naturals 18=dst
  leading : s.naturals 19=k
  zero : s.naturals 20=0
  one : s.naturals 21=1
  two : s.naturals 22=2
  flag : s.naturals 23=0
  realZero : realValue (s.reals 21)=0

theorem unit_context_call (s t : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) (hf : UnitCallFrame unitFallback s t) :
    UnitContext t b width src dst k :=
  ⟨hf.status,hf.precision.trans h.precision,
    (hf.naturals 16 (by decide)).trans h.width,
    (hf.naturals 17 (by decide)).trans h.src,
    (hf.naturals 18 (by decide)).trans h.dst,
    (hf.naturals 19 (by decide)).trans h.leading,
    (hf.naturals 20 (by decide)).trans h.zero,
    (hf.naturals 21 (by decide)).trans h.one,
    (hf.naturals 22 (by decide)).trans h.two,
    (hf.naturals 23 (by decide)).trans h.flag,
    (congrArg realValue (hf.reals 21 (by decide))).trans h.realZero⟩

@[expose] noncomputable def unitInitialize (s : MachineState unitProgram) (b : ℕ) :
    MachineState unitProgram :=
  let nn := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.naturals 20 0) 21 1) 22 2) 23 0)
      3 (s.naturals 16)) 4 (s.naturals 17)
  {s with pc:=20,naturals:=nn,reals:=Function.update s.reals 21 (roundBits b 0)}

theorem unit_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    runFrom unitProgram A tape s 7=unitInitialize s b := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,unit_code_0,unit_code_1,unit_code_2,
    unit_code_3,unit_code_4,unit_code_5,unit_code_6,unitInitialize,naturalOperation,
    unit_constant_0]

theorem unit_initialize_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hsrc : s.naturals 17=src)
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k) :
    UnitContext (unitInitialize s b) b width src dst k := by
  constructor <;> simp [unitInitialize,hs,hp,hw,hsrc,hdst,hk,roundBits,realValue,floatZero]

@[expose] def unitNormMiddle (s : MachineState unitProgram) : MachineState unitProgram :=
  let a := s.naturals 17+2*s.naturals 19
  let rr := Function.update (Function.update (Function.update s.reals 16 (s.reals 6))
    17 (s.memory a)) 18 (s.memory (a+1))
  {s with pc:=43,reals:=rr,naturals:=Function.update s.naturals 24 (a+1)}

theorem unit_norm_middle_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=36) (hs : s.status=.running)
    (h1 : s.naturals 21=1) (h2 : s.naturals 22=2) :
    runFrom unitProgram A tape s 7=unitNormMiddle s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,h1,h2,unit_code_36,unit_code_37,unit_code_38,
    unit_code_39,unit_code_40,unit_code_41,unit_code_42,unitNormMiddle,naturalOperation,
    Nat.mul_comm,Nat.add_assoc]

@[expose] def unitPhaseStart (s : MachineState unitProgram) : MachineState unitProgram :=
  {s with pc:=50,reals:=Function.update (Function.update s.reals 0 (s.reals 17)) 1 (s.reals 18)}

theorem unit_phase_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=43) (hs : s.status=.running)
    (hz : realValue (s.reals 21)=0) (hn : realValue (s.reals 16)≠0) :
    runFrom unitProgram A tape s 3=unitPhaseStart s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hn,unit_code_43,unit_code_44,unit_code_45,unitPhaseStart]

theorem unit_phase_zero_skip {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=43) (hs : s.status=.running)
    (hz : realValue (s.reals 21)=0) (hn : realValue (s.reals 16)=0) :
    runFrom unitProgram A tape s 1={s with pc:=70} := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hn,unit_code_43]

@[expose] def unitPhaseFinish (s : MachineState unitProgram) : MachineState unitProgram :=
  {s with pc:=70,reals:=Function.update (Function.update s.reals 19 (s.reals 8)) 20 (s.reals 9)}

theorem unit_phase_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=61) (hs : s.status=.running) :
    runFrom unitProgram A tape s 3=unitPhaseFinish s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,unit_code_61,unit_code_62,unit_code_63,unitPhaseFinish]

@[expose] def unitCopyStart (s : MachineState unitProgram) : MachineState unitProgram :=
  let n3 := Function.update s.naturals 3 (s.naturals 16)
  let n4 := Function.update n3 4 (s.naturals 17)
  let n5 := Function.update n4 5 2
  let n6 := Function.update n5 6 (s.naturals 17)
  let n7 := Function.update n6 7 2
  let n8 := Function.update n7 8 (s.naturals 18)
  let n9 := Function.update n8 9 2
  {s with
    pc := 80
    naturals := n9
    reals := Function.update (Function.update s.reals 0 (s.reals 21)) 1 (s.reals 21)}

theorem unit_copy_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=70) (hs : s.status=.running)
    (hz : s.naturals 20=0) (h2 : s.naturals 22=2) :
    runFrom unitProgram A tape s 9=unitCopyStart s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,h2,unit_code_70,unit_code_71,unit_code_72,
    unit_code_73,unit_code_74,unit_code_75,unit_code_76,unit_code_77,unit_code_78,
    unitCopyStart,naturalOperation]



theorem unit_copy_zero_finish {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=120) (hs : s.status=.running)
    (hz : realValue (s.reals 21)=0) (hn : realValue (s.reals 16)=0) :
    runFrom unitProgram A tape s 2={s with pc:=250} := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hn,unit_code_120,unit_code_121]

theorem unit_copy_nonzero_finish {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=120) (hs : s.status=.running)
    (hz : realValue (s.reals 21)=0) (hn : realValue (s.reals 16)≠0) :
    runFrom unitProgram A tape s 2={s with pc:=122} := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hn,unit_code_120,unit_code_121]

@[expose] def unitLeadingStart (s : MachineState unitProgram) : MachineState unitProgram :=
  let r0 := Function.update s.reals 0 (s.reals 17)
  let r1 := Function.update r0 1 (s.reals 18)
  let r2 := Function.update r1 2 (s.reals 19)
  let r3 := Function.update r2 3 (s.reals 20)
  let r4 := Function.update r3 4 (s.reals 16)
  {s with pc:=140,reals:=r4}

theorem unit_leading_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=122) (hs : s.status=.running) :
    runFrom unitProgram A tape s 5=unitLeadingStart s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,unit_code_122,unit_code_123,
    unit_code_124,unit_code_125,unit_code_126,unitLeadingStart]

@[expose] def unitStoreLeading (s : MachineState unitProgram) : MachineState unitProgram :=
  let a := s.naturals 18+2*s.naturals 19
  let nn := Function.update (Function.update (Function.update s.naturals
    24 (a+1)) 3 (s.naturals 16)) 4 (s.naturals 18)
  {s with
    pc := 160
    naturals := nn
    memory := Function.update (Function.update s.memory a (s.reals 7)) (a+1) (s.reals 8)}

theorem unit_store_leading_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=144) (hs : s.status=.running)
    (hz : s.naturals 20=0) (h1 : s.naturals 21=1) (h2 : s.naturals 22=2) :
    runFrom unitProgram A tape s 8=unitStoreLeading s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,h2,unit_code_144,unit_code_145,
    unit_code_146,unit_code_147,unit_code_148,unit_code_149,unit_code_150,unit_code_151,
    unitStoreLeading,naturalOperation,Nat.mul_comm,Nat.add_assoc]

@[expose] def unitNormalizeStart (s : MachineState unitProgram) : MachineState unitProgram :=
  let nn := Function.update (Function.update (Function.update s.naturals
    3 (s.naturals 16)) 4 (s.naturals 18)) 5 (s.naturals 18)
  {s with pc:=190,naturals:=nn,reals:=Function.update s.reals 2 (s.reals 6)}

theorem unit_normalize_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=176) (hs : s.status=.running)
    (hz : s.naturals 20=0) :
    runFrom unitProgram A tape s 5=unitNormalizeStart s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,unit_code_176,unit_code_177,
    unit_code_178,unit_code_179,unit_code_180,unitNormalizeStart,naturalOperation]

@[expose] def unitNormalizeFinish (s : MachineState unitProgram) : MachineState unitProgram :=
  {s with pc:=250,naturals:=Function.update s.naturals 23 (s.naturals 9)}

theorem unit_normalize_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (hpc : s.pc=213) (hs : s.status=.running)
    (hz : s.naturals 20=0) :
    runFrom unitProgram A tape s 2=unitNormalizeFinish s := by
  apply unit_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,unit_code_213,unit_code_214,
    unitNormalizeFinish,naturalOperation]


end SchurFormal.QRUnitVM
