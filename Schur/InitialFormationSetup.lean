module
public import Schur.InitialFormationControl
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure FormationContext (s : MachineState formationProgram)
    (b n input sample scaled out width J ell entryCap used : ℕ) (gamma : ℝ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 128=n
  inputBase : s.naturals 129=input
  sampleBase : s.naturals 130=sample
  scaledBase : s.naturals 131=scaled
  outputBase : s.naturals 132=out
  sampleWidth : s.naturals 133=width
  terms : s.naturals 134=J
  cutoff : s.naturals 135=ell
  capacity : s.naturals 136=entryCap
  used : s.naturals 137=used
  size : s.naturals 138=n*n
  components : s.naturals 139=2*n*n
  zero : s.naturals 140=0
  one : s.naturals 141=1
  two : s.naturals 142=2
  flag : s.naturals 143=0
  gamma : realValue (s.reals 32)=gamma
  logTwo : realValue (s.reals 33)=samplerReducedLog b J 2
  pi : realValue (s.reals 34)=samplerRoundedPi b J

@[expose] def formationInitialize (s : MachineState formationProgram) : MachineState formationProgram:=
  let size:=s.naturals 128*s.naturals 128
  let count:=size*2
  let n0:=Function.update s.naturals 140 0
  let n1:=Function.update n0 141 1
  let n2:=Function.update n1 142 2
  let n3:=Function.update n2 143 0
  let n4:=Function.update n3 137 0
  let n5:=Function.update n4 138 size
  let n6:=Function.update n5 139 count
  let n7:=Function.update n6 3 count
  let n8:=Function.update n7 4 (s.naturals 129)
  {s with pc:=100,naturals:=n8}

theorem formation_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom formationProgram A tape s 9=formationInitialize s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,formationInitialize,naturalOperation,
    formation_code_0,formation_code_1,formation_code_2,formation_code_3,formation_code_4,
    formation_code_5,formation_code_6,formation_code_7,formation_code_8]

theorem formation_initialize_context (s : MachineState formationProgram)
    (b n input sample scaled out width J ell entryCap : ℕ) (gamma : ℝ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 128=n) (hi : s.naturals 129=input) (hg : s.naturals 130=sample)
    (ht : s.naturals 131=scaled) (ho : s.naturals 132=out) (hw : s.naturals 133=width)
    (hJ : s.naturals 134=J) (hell : s.naturals 135=ell) (hE : s.naturals 136=entryCap)
    (hgamma : realValue (s.reals 32)=gamma)
    (h2 : realValue (s.reals 33)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 34)=samplerRoundedPi b J) :
    FormationContext (formationInitialize s) b n input sample scaled out width J ell entryCap 0 gamma := by
  constructor <;>simp [formationInitialize,hs,hp,hn,hi,hg,ht,ho,hw,hJ,hell,hE,hgamma,h2,hpi,Nat.mul_comm,Nat.mul_assoc]

@[expose] def formationSampleStart (s : MachineState formationProgram) : MachineState formationProgram:=
  let n0:=Function.update s.naturals 3 (s.naturals 133)
  let n1:=Function.update n0 4 (s.naturals 134)
  let n2:=Function.update n1 5 (s.naturals 135)
  let n3:=Function.update n2 6 (s.naturals 138)
  let n4:=Function.update n3 7 (s.naturals 130)
  let n5:=Function.update n4 8 (s.naturals 137)
  let n6:=Function.update n5 9 (s.naturals 136)
  let r0:=Function.update s.reals 13 (s.reals 33)
  let r1:=Function.update r0 22 (s.reals 34)
  {s with pc:=200,naturals:=n6,reals:=r1}

theorem formation_sample_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=110) (hs : s.status=.running)
    (hz : s.naturals 140=0) :
    runFrom formationProgram A tape s 10=formationSampleStart s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,formationSampleStart,naturalOperation,
    formation_input_return_code,formation_code_111,formation_code_112,formation_code_113,
    formation_code_114,formation_code_115,formation_code_116,formation_code_117,
    formation_code_118,formation_code_119]

@[expose] def formationScaleStart (s : MachineState formationProgram) : MachineState formationProgram:=
  let n0:=Function.update s.naturals 3 (s.naturals 139)
  let n1:=Function.update n0 4 (s.naturals 131)
  let n2:=Function.update n1 5 0
  let n3:=Function.update n2 6 (s.naturals 131)
  {s with pc:=750,naturals:=n3,reals:=Function.update s.reals 1 (s.reals 32)}

theorem formation_scale_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=718) (hs : s.status=.running)
    (hf : s.naturals 11=0) (hz : s.naturals 140=0) (h1 : s.naturals 141=1) :
    runFrom formationProgram A tape s 7=formationScaleStart s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hf,hz,h1,formationScaleStart,naturalOperation,
    formation_divide_return_code,formation_code_719,formation_code_720,formation_code_721,
    formation_code_722,formation_code_723,formation_code_724]

@[expose] def formationAddStart (s : MachineState formationProgram) : MachineState formationProgram:=
  let n0:=Function.update s.naturals 3 (s.naturals 139)
  let n1:=Function.update n0 4 (s.naturals 129)
  let n2:=Function.update n1 5 (s.naturals 131)
  let n3:=Function.update n2 6 (s.naturals 132)
  {s with pc:=800,naturals:=n3}

theorem formation_add_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=768) (hs : s.status=.running)
    (hz : s.naturals 140=0) :
    runFrom formationProgram A tape s 5=formationAddStart s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,formationAddStart,naturalOperation,
    formation_scale_return_code,formation_code_769,formation_code_770,formation_code_771,formation_code_772]

theorem formation_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=818) (hs : s.status=.running) :
    runFrom formationProgram A tape s 2={s with pc:=900} := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,formation_add_return_code,formation_code_819]

@[expose] def formationRejected (s : MachineState formationProgram) : MachineState formationProgram:=
  {s with pc:=900,naturals:=Function.update s.naturals 143 1}

theorem formation_reject_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=880) (hs : s.status=.running) :
    runFrom formationProgram A tape s 1=formationRejected s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,formation_code_880,formationRejected]

end SchurFormal.InitialFormationVM
