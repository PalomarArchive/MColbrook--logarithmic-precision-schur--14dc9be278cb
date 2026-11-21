module

public import Schur.QRApplyScalarCalls
public import Schur.QRApplyLayout

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance applyControlLinked_reals :
    NeZero (linkedProgram applyShape applyConstants applyFallback applyBlocks).realRegisters :=
  ⟨by change (16 : ℕ)≠0;decide⟩

local instance applyControl_decidable (pc : Fin 401) : Decidable (ApplyControl pc) := by
  unfold ApplyControl
  infer_instance

theorem apply_state_ext {s t : MachineState applyProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

theorem apply_code_0 : applyProgram.code 0=.natural 40 0 1 :=
  apply_control_code 0 (by decide)

theorem apply_code_1 : applyProgram.code 1=.natural 41 1 2 :=
  apply_control_code 1 (by decide)

theorem apply_code_2 : applyProgram.code 2=.natural 42 2 3 :=
  apply_control_code 2 (by decide)

theorem apply_code_3 : applyProgram.code 3=.naturalArithmetic .mul 43 32 42 4 :=
  apply_control_code 3 (by decide)

theorem apply_code_4 : applyProgram.code 4=.naturalArithmetic .add 36 35 43 5 :=
  apply_control_code 4 (by decide)

theorem apply_code_5 : applyProgram.code 5=.naturalArithmetic .mul 44 43 32 6 :=
  apply_control_code 5 (by decide)

theorem apply_code_6 : applyProgram.code 6=.naturalArithmetic .add 37 36 44 7 :=
  apply_control_code 6 (by decide)

theorem apply_code_7 : applyProgram.code 7=.naturalArithmetic .add 38 37 43 8 :=
  apply_control_code 7 (by decide)

theorem apply_code_8 : applyProgram.code 8=.naturalArithmetic .add 3 32 40 9 :=
  apply_control_code 8 (by decide)

theorem apply_code_9 : applyProgram.code 9=.naturalArithmetic .add 4 33 40 10 :=
  apply_control_code 9 (by decide)

theorem apply_code_10 : applyProgram.code 10=.naturalArithmetic .add 5 42 40 11 :=
  apply_control_code 10 (by decide)

theorem apply_code_11 : applyProgram.code 11=.naturalArithmetic .add 6 35 40 12 :=
  apply_control_code 11 (by decide)

theorem apply_code_12 : applyProgram.code 12=.naturalArithmetic .add 7 42 40 13 :=
  apply_control_code 12 (by decide)

theorem apply_code_13 : applyProgram.code 13=.naturalArithmetic .add 8 41 40 20 :=
  apply_control_code 13 (by decide)

theorem apply_code_46 : applyProgram.code 46=.naturalArithmetic .add 3 32 40 47 :=
  apply_control_code 46 (by decide)

theorem apply_code_47 : applyProgram.code 47=.naturalArithmetic .add 4 34 40 48 :=
  apply_control_code 47 (by decide)

theorem apply_code_48 : applyProgram.code 48=.naturalArithmetic .add 5 43 40 49 :=
  apply_control_code 48 (by decide)

theorem apply_code_49 : applyProgram.code 49=.naturalArithmetic .add 6 36 40 50 :=
  apply_control_code 49 (by decide)

theorem apply_code_50 : applyProgram.code 50=.naturalArithmetic .add 7 43 40 51 :=
  apply_control_code 50 (by decide)

theorem apply_code_51 : applyProgram.code 51=.naturalArithmetic .add 8 40 40 70 :=
  apply_control_code 51 (by decide)

theorem apply_code_96 : applyProgram.code 96=.naturalArithmetic .add 0 32 40 97 :=
  apply_control_code 96 (by decide)

theorem apply_code_97 : applyProgram.code 97=.naturalArithmetic .add 3 35 40 98 :=
  apply_control_code 97 (by decide)

theorem apply_code_98 : applyProgram.code 98=.naturalArithmetic .add 4 36 40 130 :=
  apply_control_code 98 (by decide)

theorem apply_code_211 : applyProgram.code 211=.jump 220 :=
  apply_control_code 211 (by decide)

theorem apply_code_223 : applyProgram.code 223=.naturalArithmetic .add 3 32 40 224 :=
  apply_control_code 223 (by decide)

theorem apply_code_224 : applyProgram.code 224=.naturalArithmetic .add 4 33 40 225 :=
  apply_control_code 224 (by decide)

theorem apply_code_225 : applyProgram.code 225=.naturalArithmetic .add 5 42 40 226 :=
  apply_control_code 225 (by decide)

theorem apply_code_226 : applyProgram.code 226=.naturalArithmetic .add 6 34 40 227 :=
  apply_control_code 226 (by decide)

theorem apply_code_227 : applyProgram.code 227=.naturalArithmetic .add 7 43 40 228 :=
  apply_control_code 227 (by decide)

theorem apply_code_228 : applyProgram.code 228=.naturalArithmetic .add 8 37 40 229 :=
  apply_control_code 228 (by decide)

theorem apply_code_229 : applyProgram.code 229=.naturalArithmetic .add 9 42 40 250 :=
  apply_control_code 229 (by decide)

theorem apply_code_291 : applyProgram.code 291=.naturalArithmetic .add 3 32 40 292 :=
  apply_control_code 291 (by decide)

theorem apply_code_292 : applyProgram.code 292=.naturalArithmetic .add 4 41 40 293 :=
  apply_control_code 292 (by decide)

theorem apply_code_293 : applyProgram.code 293=.naturalArithmetic .add 5 37 40 294 :=
  apply_control_code 293 (by decide)

theorem apply_code_294 : applyProgram.code 294=.naturalArithmetic .add 6 34 40 295 :=
  apply_control_code 294 (by decide)

theorem apply_code_295 : applyProgram.code 295=.naturalArithmetic .add 7 41 40 296 :=
  apply_control_code 295 (by decide)

theorem apply_code_296 : applyProgram.code 296=.naturalArithmetic .add 8 32 40 297 :=
  apply_control_code 296 (by decide)

theorem apply_code_297 : applyProgram.code 297=.naturalArithmetic .add 9 40 40 298 :=
  apply_control_code 297 (by decide)

theorem apply_code_298 : applyProgram.code 298=.naturalArithmetic .add 10 40 40 299 :=
  apply_control_code 298 (by decide)

theorem apply_code_299 : applyProgram.code 299=.naturalArithmetic .add 11 40 40 300 :=
  apply_control_code 299 (by decide)

theorem apply_code_300 : applyProgram.code 300=.naturalArithmetic .add 12 40 40 320 :=
  apply_control_code 300 (by decide)

theorem apply_code_361 : applyProgram.code 361=.jump 400 :=
  apply_control_code 361 (by decide)

theorem apply_code_400 : applyProgram.code 400=.halt 0 :=
  apply_control_code 400 (by decide)

theorem apply_code_45 : applyProgram.code 45=.jump 46 :=
  apply_return_code [] [applyReverseY,applyDot,applyCoefficient,applyAxpy,applyCopy] applyReverseW rfl

theorem apply_code_95 : applyProgram.code 95=.jump 96 :=
  apply_return_code [applyReverseW] [applyDot,applyCoefficient,applyAxpy,applyCopy] applyReverseY rfl

theorem apply_code_190 : applyProgram.code 190=.jump 211 :=
  apply_return_code [applyReverseW,applyReverseY] [applyCoefficient,applyAxpy,applyCopy] applyDot rfl

theorem apply_code_222 : applyProgram.code 222=.jump 223 :=
  apply_return_code [applyReverseW,applyReverseY,applyDot] [applyAxpy,applyCopy] applyCoefficient rfl

theorem apply_code_290 : applyProgram.code 290=.jump 291 :=
  apply_return_code [applyReverseW,applyReverseY,applyDot,applyCoefficient] [applyCopy] applyAxpy rfl

theorem apply_code_360 : applyProgram.code 360=.jump 361 :=
  apply_return_code [applyReverseW,applyReverseY,applyDot,applyCoefficient,applyAxpy] [] applyCopy rfl

structure ApplyContext (s : MachineState applyProgram) (b width w y work : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 32=width
  wbase : s.naturals 33=w
  ybase : s.naturals 34=y
  workbase : s.naturals 35=work
  right : s.naturals 36=applyRightBase width work
  out : s.naturals 37=applyOutBase width work
  endpoint : s.naturals 38=applyWorkspaceEnd width work
  zero : s.naturals 40=0
  one : s.naturals 41=1
  two : s.naturals 42=2
  stride : s.naturals 43=2*width
  square : s.naturals 44=2*width*width

theorem apply_context_call (s t : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) (hf : ApplyCallFrame applyFallback s t) :
    ApplyContext t b width w y work :=
  ⟨hf.status,hf.precision.trans h.precision,
    (hf.naturals 32 (by decide)).trans h.order,
    (hf.naturals 33 (by decide)).trans h.wbase,
    (hf.naturals 34 (by decide)).trans h.ybase,
    (hf.naturals 35 (by decide)).trans h.workbase,
    (hf.naturals 36 (by decide)).trans h.right,
    (hf.naturals 37 (by decide)).trans h.out,
    (hf.naturals 38 (by decide)).trans h.endpoint,
    (hf.naturals 40 (by decide)).trans h.zero,
    (hf.naturals 41 (by decide)).trans h.one,
    (hf.naturals 42 (by decide)).trans h.two,
    (hf.naturals 43 (by decide)).trans h.stride,
    (hf.naturals 44 (by decide)).trans h.square⟩

@[expose] def applyInitialize (s : MachineState applyProgram) : MachineState applyProgram :=
  let width := s.naturals 32
  let w := s.naturals 33
  let work := s.naturals 35
  let n40 := Function.update s.naturals 40 0
  let n41 := Function.update n40 41 1
  let n42 := Function.update n41 42 2
  let n43 := Function.update n42 43 (2*width)
  let n36 := Function.update n43 36 (applyRightBase width work)
  let n44 := Function.update n36 44 (2*width*width)
  let n37 := Function.update n44 37 (applyOutBase width work)
  let n38 := Function.update n37 38 (applyWorkspaceEnd width work)
  let n3 := Function.update n38 3 width
  let n4 := Function.update n3 4 w
  let n5 := Function.update n4 5 2
  let n6 := Function.update n5 6 work
  let n7 := Function.update n6 7 2
  let n8 := Function.update n7 8 1
  {s with pc:=20,naturals:=n8}

theorem apply_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom applyProgram A tape s 14=applyInitialize s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,apply_code_0,apply_code_1,apply_code_2,apply_code_3,apply_code_4,apply_code_5,apply_code_6,apply_code_7,apply_code_8,apply_code_9,apply_code_10,apply_code_11,apply_code_12,apply_code_13,
    applyInitialize,naturalOperation,applyRightBase,applyOutBase,applyWorkspaceEnd,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem apply_initialize_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work) :
    ApplyContext (applyInitialize s) b width w y work := by
  constructor <;> simp [applyInitialize,hs,hp,hm,hw,hy,hwork]

@[expose] def applyYStart (s : MachineState applyProgram) : MachineState applyProgram :=
  let n3 := Function.update s.naturals 3 (s.naturals 32)
  let n4 := Function.update n3 4 (s.naturals 34)
  let n5 := Function.update n4 5 (s.naturals 43)
  let n6 := Function.update n5 6 (s.naturals 36)
  let n7 := Function.update n6 7 (s.naturals 43)
  let n8 := Function.update n7 8 0
  {s with pc:=70,naturals:=n8}

theorem applyYStart_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=45) (hs : s.status=.running)
    (hz : s.naturals 40=0) :
    runFrom applyProgram A tape s 7=applyYStart s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,apply_code_45,apply_code_46,apply_code_47,apply_code_48,apply_code_49,apply_code_50,apply_code_51,applyYStart,naturalOperation]

@[expose] def applyDotStart (s : MachineState applyProgram) : MachineState applyProgram :=
  let n0 := Function.update s.naturals 0 (s.naturals 32)
  let n3 := Function.update n0 3 (s.naturals 35)
  let n4 := Function.update n3 4 (s.naturals 36)
  {s with pc:=130,naturals:=n4}

theorem applyDotStart_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=95) (hs : s.status=.running)
    (hz : s.naturals 40=0) :
    runFrom applyProgram A tape s 4=applyDotStart s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,apply_code_95,apply_code_96,apply_code_97,apply_code_98,applyDotStart,naturalOperation]

@[expose] def applyCoefficientStart (s : MachineState applyProgram) : MachineState applyProgram :=
  {s with pc:=220}

theorem applyCoefficientStart_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=190) (hs : s.status=.running)
     :
    runFrom applyProgram A tape s 2=applyCoefficientStart s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,apply_code_190,apply_code_211,applyCoefficientStart,naturalOperation]

@[expose] def applyAxpyStart (s : MachineState applyProgram) : MachineState applyProgram :=
  let n3 := Function.update s.naturals 3 (s.naturals 32)
  let n4 := Function.update n3 4 (s.naturals 33)
  let n5 := Function.update n4 5 (s.naturals 42)
  let n6 := Function.update n5 6 (s.naturals 34)
  let n7 := Function.update n6 7 (s.naturals 43)
  let n8 := Function.update n7 8 (s.naturals 37)
  let n9 := Function.update n8 9 (s.naturals 42)
  {s with pc:=250,naturals:=n9}

theorem applyAxpyStart_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=222) (hs : s.status=.running)
    (hz : s.naturals 40=0) :
    runFrom applyProgram A tape s 8=applyAxpyStart s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,apply_code_222,apply_code_223,apply_code_224,apply_code_225,apply_code_226,apply_code_227,apply_code_228,apply_code_229,applyAxpyStart,naturalOperation]

@[expose] def applyCopyStart (s : MachineState applyProgram) : MachineState applyProgram :=
  let n3 := Function.update s.naturals 3 (s.naturals 32)
  let n4 := Function.update n3 4 (s.naturals 41)
  let n5 := Function.update n4 5 (s.naturals 37)
  let n6 := Function.update n5 6 (s.naturals 34)
  let n7 := Function.update n6 7 (s.naturals 41)
  let n8 := Function.update n7 8 (s.naturals 32)
  let n9 := Function.update n8 9 0
  let n10 := Function.update n9 10 0
  let n11 := Function.update n10 11 0
  let n12 := Function.update n11 12 0
  {s with pc:=320,naturals:=n12}

theorem applyCopyStart_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=290) (hs : s.status=.running)
    (hz : s.naturals 40=0) :
    runFrom applyProgram A tape s 11=applyCopyStart s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,apply_code_290,apply_code_291,apply_code_292,apply_code_293,apply_code_294,apply_code_295,apply_code_296,apply_code_297,apply_code_298,apply_code_299,apply_code_300,applyCopyStart,naturalOperation]

@[expose] def applyFinish (s : MachineState applyProgram) : MachineState applyProgram :=
  {s with pc:=400}

theorem applyFinish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (hpc : s.pc=360) (hs : s.status=.running)
     :
    runFrom applyProgram A tape s 2=applyFinish s := by
  apply apply_state_ext
  all_goals simp [runFrom,transition,hpc,hs,apply_code_360,apply_code_361,applyFinish,naturalOperation]

end SchurFormal.QRApplyVM
