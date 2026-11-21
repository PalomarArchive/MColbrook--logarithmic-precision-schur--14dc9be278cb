module
public import Schur.QRTriangularMaskCalls
public import Schur.Rounding
public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance triMaskControlLinked_reals :
    NeZero (linkedProgram triMaskShape triMaskConstants triMaskFallback triMaskBlocks).realRegisters :=
  ⟨by change (8 : ℕ)≠0;decide⟩
local instance triMaskControl_decidable (pc : Fin 151) : Decidable (TriMaskControl pc) := by
  unfold TriMaskControl
  infer_instance

theorem triMask_state_ext {s t : MachineState triMaskProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

theorem triMask_constant_0 : triMaskProgram.constants 0=0 := rfl
theorem triMask_constant_1 : triMaskProgram.constants 1=1 := rfl

theorem triMask_code_0 : triMaskProgram.code 0=.natural 20 0 1 :=
  triMask_control_code 0 (by decide)

theorem triMask_code_1 : triMaskProgram.code 1=.natural 21 1 2 :=
  triMask_control_code 1 (by decide)

theorem triMask_code_2 : triMaskProgram.code 2=.naturalArithmetic .add 22 16 21 3 :=
  triMask_control_code 2 (by decide)

theorem triMask_code_3 : triMaskProgram.code 3=.naturalArithmetic .add 23 19 21 4 :=
  triMask_control_code 3 (by decide)

theorem triMask_code_4 : triMaskProgram.code 4=.literal 0 0 5 :=
  triMask_control_code 4 (by decide)

theorem triMask_code_5 : triMaskProgram.code 5=.naturalArithmetic .add 3 22 20 6 :=
  triMask_control_code 5 (by decide)

theorem triMask_code_6 : triMaskProgram.code 6=.naturalArithmetic .add 4 18 20 20 :=
  triMask_control_code 6 (by decide)

theorem triMask_code_31 : triMaskProgram.code 31=.literal 0 1 32 :=
  triMask_control_code 31 (by decide)

theorem triMask_code_32 : triMaskProgram.code 32=.naturalArithmetic .add 3 23 20 33 :=
  triMask_control_code 32 (by decide)

theorem triMask_code_33 : triMaskProgram.code 33=.naturalArithmetic .add 4 18 20 50 :=
  triMask_control_code 33 (by decide)

theorem triMask_code_61 : triMaskProgram.code 61=.naturalArithmetic .add 0 16 20 62 :=
  triMask_control_code 61 (by decide)

theorem triMask_code_62 : triMaskProgram.code 62=.naturalArithmetic .add 3 17 20 63 :=
  triMask_control_code 62 (by decide)

theorem triMask_code_63 : triMaskProgram.code 63=.naturalArithmetic .add 4 18 20 80 :=
  triMask_control_code 63 (by decide)

theorem triMask_code_131 : triMaskProgram.code 131=.jump 150 :=
  triMask_control_code 131 (by decide)

theorem triMask_code_150 : triMaskProgram.code 150=.halt 0 :=
  triMask_control_code 150 (by decide)

theorem triMask_code_30 : triMaskProgram.code 30=.jump 31 :=
  triMask_return_code [] [triMaskOne,triMaskCore] triMaskZero rfl
theorem triMask_code_60 : triMaskProgram.code 60=.jump 61 :=
  triMask_return_code [triMaskZero] [triMaskCore] triMaskOne rfl
theorem triMask_code_130 : triMaskProgram.code 130=.jump 131 :=
  triMask_return_code [triMaskZero,triMaskOne] [] triMaskCore rfl

structure TriMaskContext (s : MachineState triMaskProgram) (b width base marker t : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 16=width
  matrixBase : s.naturals 17=base
  markerBase : s.naturals 18=marker
  through : s.naturals 19=t
  zero : s.naturals 20=0
  one : s.naturals 21=1
  widthCount : s.naturals 22=width+1
  prefixCount : s.naturals 23=t+1

theorem triMask_context_call (s q : MachineState triMaskProgram) (b width base marker t : ℕ)
    (h : TriMaskContext s b width base marker t) (hf : TriMaskCallFrame triMaskFallback s q) :
    TriMaskContext q b width base marker t :=
  ⟨hf.status,hf.precision.trans h.precision,
    (hf.naturals 16 (by decide)).trans h.order,
    (hf.naturals 17 (by decide)).trans h.matrixBase,
    (hf.naturals 18 (by decide)).trans h.markerBase,
    (hf.naturals 19 (by decide)).trans h.through,
    (hf.naturals 20 (by decide)).trans h.zero,
    (hf.naturals 21 (by decide)).trans h.one,
    (hf.naturals 22 (by decide)).trans h.widthCount,
    (hf.naturals 23 (by decide)).trans h.prefixCount⟩

@[expose] noncomputable def triMaskInitialize (s : MachineState triMaskProgram) (b : ℕ) :
    MachineState triMaskProgram :=
  let n0 := Function.update s.naturals 20 0
  let n1 := Function.update n0 21 1
  let n2 := Function.update n1 22 (s.naturals 16+1)
  let n3 := Function.update n2 23 (s.naturals 19+1)
  let n4 := Function.update n3 3 (s.naturals 16+1)
  let n5 := Function.update n4 4 (s.naturals 18)
  {s with pc:=20,naturals:=n5,reals:=Function.update s.reals 0 (roundBits b 0)}

theorem triMask_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    runFrom triMaskProgram A tape s 7=triMaskInitialize s b := by
  apply triMask_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,triMask_code_0,triMask_code_1,triMask_code_2,
    triMask_code_3,triMask_code_4,triMask_code_5,triMask_code_6,triMaskInitialize,
    naturalOperation,triMask_constant_0]

theorem triMask_initialize_context (s : MachineState triMaskProgram) (b width base marker t : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hbase : s.naturals 17=base)
    (hmarker : s.naturals 18=marker) (ht : s.naturals 19=t) :
    TriMaskContext (triMaskInitialize s b) b width base marker t := by
  constructor <;> simp [triMaskInitialize,hs,hp,hw,hbase,hmarker,ht]

@[expose] noncomputable def triMaskOneStart (s : MachineState triMaskProgram) (b : ℕ) :
    MachineState triMaskProgram :=
  let nn := Function.update (Function.update s.naturals 3 (s.naturals 23)) 4 (s.naturals 18)
  {s with pc:=50,naturals:=nn,reals:=Function.update s.reals 0 (roundBits b 1)}

theorem triMask_one_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram) (b : ℕ)
    (hpc : s.pc=30) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 20=0) :
    runFrom triMaskProgram A tape s 4=triMaskOneStart s b := by
  apply triMask_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,triMask_code_30,triMask_code_31,
    triMask_code_32,triMask_code_33,triMaskOneStart,naturalOperation,triMask_constant_1]

theorem triMask_one_start_context (s : MachineState triMaskProgram) (b width base marker t : ℕ)
    (h : TriMaskContext s b width base marker t) :
    TriMaskContext (triMaskOneStart s b) b width base marker t := by
  constructor <;> simp [triMaskOneStart,h.status,h.precision,h.order,h.matrixBase,
    h.markerBase,h.through,h.zero,h.one,h.widthCount,h.prefixCount]

@[expose] def triMaskCoreStart (s : MachineState triMaskProgram) : MachineState triMaskProgram :=
  let nn := Function.update (Function.update (Function.update s.naturals
    0 (s.naturals 16)) 3 (s.naturals 17)) 4 (s.naturals 18)
  {s with pc:=80,naturals:=nn}

theorem triMask_core_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram)
    (hpc : s.pc=60) (hs : s.status=.running) (hz : s.naturals 20=0) :
    runFrom triMaskProgram A tape s 4=triMaskCoreStart s := by
  apply triMask_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,triMask_code_60,triMask_code_61,
    triMask_code_62,triMask_code_63,triMaskCoreStart,naturalOperation]

theorem triMask_core_start_context (s : MachineState triMaskProgram) (b width base marker t : ℕ)
    (h : TriMaskContext s b width base marker t) :
    TriMaskContext (triMaskCoreStart s) b width base marker t := by
  constructor <;> simp [triMaskCoreStart,h.status,h.precision,h.order,h.matrixBase,
    h.markerBase,h.through,h.zero,h.one,h.widthCount,h.prefixCount]

@[expose] def triMaskFinish (s : MachineState triMaskProgram) : MachineState triMaskProgram :=
  {s with pc:=150}

theorem triMask_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram) (hpc : s.pc=130) (hs : s.status=.running) :
    runFrom triMaskProgram A tape s 2=triMaskFinish s := by
  apply triMask_state_ext
  all_goals simp [runFrom,transition,hpc,hs,triMask_code_130,triMask_code_131,triMaskFinish]

end SchurFormal.QRTriMaskVM
