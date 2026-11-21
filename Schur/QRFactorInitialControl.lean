module
public import Schur.QRFactorStepControl
public import Schur.QRFactorIdentityCall
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000

@[expose] def factorInputConfig (width input rbase : ℕ) : Config :=
  ⟨width,width,input,rbase,width,width,0,0,0,0⟩

@[expose] def factorInitialize (s : MachineState factorProgram) : MachineState factorProgram :=
  let n0 := Function.update s.naturals 60 0
  let n1 := Function.update n0 61 1
  let n2 := Function.update n1 62 2
  let n3 := Function.update n2 63 0
  let n4 := Function.update n3 56 (s.naturals 52)
  let n5 := Function.update n4 0 (s.naturals 48*2)
  let n6 := Function.update n5 57 (s.naturals 52+s.naturals 48*2)
  let n7 := Function.update n6 58 (s.naturals 52+s.naturals 48*2+s.naturals 48*2)
  let n8 := Function.update n7 3 (s.naturals 48)
  let n9 := Function.update n8 4 (s.naturals 48)
  let n10 := Function.update n9 5 (s.naturals 49)
  let n11 := Function.update n10 6 (s.naturals 50)
  let n12 := Function.update n11 7 (s.naturals 48)
  let n13 := Function.update n12 8 (s.naturals 48)
  let n14 := Function.update n13 9 0
  let n15 := Function.update n14 10 0
  let n16 := Function.update n15 11 0
  let n17 := Function.update n16 12 0
  {s with pc:=100,naturals:=n17}

theorem factor_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom factorProgram A tape s 18=factorInitialize s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,factorInitialize,naturalOperation,
    factor_code_0,    factor_code_1,    factor_code_2,    factor_code_3,    factor_code_4,    factor_code_5,    factor_code_6,    factor_code_7,    factor_code_8,    factor_code_9,    factor_code_10,    factor_code_11,    factor_code_12,    factor_code_13,    factor_code_14,    factor_code_15,    factor_code_16,    factor_code_17]

theorem factor_initialize_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 48=width) (hi : s.naturals 49=input)
    (hr : s.naturals 50=rbase) (hu : s.naturals 51=ubase) (hw : s.naturals 52=scratch) :
    FactorContext (factorInitialize s) b width input rbase ubase scratch := by
  constructor <;> simp [factorInitialize,hs,hp,hm,hi,hr,hu,hw,factorWBase,factorApplyWork] <;> omega

theorem factor_initialize_inputs (s : MachineState factorProgram)
    (width input rbase : ℕ) (hs : s.status=.running)
    (hm : s.naturals 48=width) (hi : s.naturals 49=input) (hr : s.naturals 50=rbase) :
    Inputs (projectState (factorInputCopyEmbedding factorFallback).toRegisterEmbedding 0
      (factorInitialize s)) (factorInputConfig width input rbase) := by
  constructor
  · exact hs
  · change (factorInitialize s).naturals 3=width
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 4=width
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 5=input
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 6=rbase
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 7=width
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 8=width
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 9=0
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 10=0
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 11=0
    simp [factorInitialize,hm,hi,hr]
  · change (factorInitialize s).naturals 12=0
    simp [factorInitialize,hm,hi,hr]

@[expose] noncomputable def factorZeroStart (s : MachineState factorProgram) (b : ℕ) :
    MachineState factorProgram :=
  let n0 := Function.update s.naturals 0 (s.naturals 48*s.naturals 48)
  let n1 := Function.update n0 3 (s.naturals 48*s.naturals 48*2)
  let n2 := Function.update n1 4 (s.naturals 51)
  {s with pc:=150,naturals:=n2,reals:=Function.update s.reals 0 (roundBits b 0)}

theorem factor_zero_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b : ℕ)
    (hpc : s.pc=140) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 60=0) (h2 : s.naturals 62=2) :
    runFrom factorProgram A tape s 5=factorZeroStart s b := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,h2,factor_code_140,factor_code_141,
    factor_code_142,factor_code_143,factor_code_144,factorZeroStart,naturalOperation,
    factor_constant_0]

@[expose] noncomputable def factorIdentityStart (s : MachineState factorProgram) (b : ℕ) :
    MachineState factorProgram :=
  let n0 := Function.update s.naturals 3 (s.naturals 48)
  let n1 := Function.update n0 4 (s.naturals 51)
  let n2 := Function.update n1 0 (s.naturals 48+1)
  let n3 := Function.update n2 5 ((s.naturals 48+1)*2)
  {s with pc:=170,naturals:=n3,reals:=Function.update s.reals 0 (roundBits b 1)}

theorem factor_identity_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b : ℕ)
    (hpc : s.pc=160) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 60=0) (h1 : s.naturals 61=1) (h2 : s.naturals 62=2) :
    runFrom factorProgram A tape s 6=factorIdentityStart s b := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,h1,h2,factor_code_160,factor_code_161,
    factor_code_162,factor_code_163,factor_code_164,factor_code_165,factorIdentityStart,
    naturalOperation,factor_constant_1]

@[expose] def factorLoopStart (s : MachineState factorProgram) : MachineState factorProgram :=
  {s with pc:=190,naturals:=Function.update s.naturals 53 0}

theorem factor_loop_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=180) (hs : s.status=.running)
    (hz : s.naturals 60=0) :
    runFrom factorProgram A tape s 2=factorLoopStart s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,factor_code_180,factor_code_181,
    factorLoopStart,naturalOperation]

theorem factorZeroStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorZeroStart s b) b width input rbase ubase scratch := by
  constructor <;> simp [factorZeroStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorIdentityStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorIdentityStart s b) b width input rbase ubase scratch := by
  constructor <;> simp [factorIdentityStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorLoopStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorLoopStart s) b width input rbase ubase scratch := by
  constructor <;> simp [factorLoopStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

end SchurFormal.QRFactorVM
