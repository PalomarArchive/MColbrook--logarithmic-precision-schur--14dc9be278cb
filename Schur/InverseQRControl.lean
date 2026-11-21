module
public import Schur.InverseQRProgram
public section
namespace SchurFormal.InverseQRVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem inverse_state_ext {s t : MachineState inverseProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by cases s;cases t;simp_all

@[expose] def InverseControl (pc : Fin 2101) : Prop:=
  pc.val<100 ∨ (1601≤pc.val ∧ pc.val<1700) ∨ 2001≤pc.val

theorem inverse_control_code (pc : Fin 2101) (h : InverseControl pc) :
    inverseProgram.code pc=inverseFallback pc := by
  have hf : blockCodeAt inverseFactor pc=none := by
    apply blockCodeAt_none
    intro i eq
    have hv:=congrArg Fin.val eq
    have hi:=i.isLt
    change 100+i.val=pc.val at hv
    change i.val<1501 at hi
    unfold InverseControl at h
    omega
  have hs : blockCodeAt inverseSolve pc=none := by
    apply blockCodeAt_none
    intro i eq
    have hv:=congrArg Fin.val eq
    have hi:=i.isLt
    change 1700+i.val=pc.val at hv
    change i.val<301 at hi
    unfold InverseControl at h
    omega
  change linkedCode inverseFallback [inverseFactor,inverseSolve] pc=_
  simp only [linkedCode,hf,hs,Option.getD_none]

theorem inverse_factor_return_code : inverseProgram.code 1600=.jump 1601 :=
  linkedCode_return inverseFallback [] [inverseSolve] inverseFactor (by intro a ha;simp at ha)

theorem inverse_solve_return_code : inverseProgram.code 2000=.jump 2001 := by
  apply linkedCode_return inverseFallback [inverseFactor] [] inverseSolve
  intro a ha
  simp only [List.mem_singleton] at ha
  subst a
  intro i j eq
  have hv:=congrArg Fin.val eq
  have hi:=i.isLt
  have hj:=j.isLt
  change 100+i.val=1700+j.val at hv
  change i.val<1501 at hi
  change j.val<301 at hj
  omega

theorem inverse_code_0 : inverseProgram.code 0=.natural 76 0 1:=inverse_control_code 0 (by unfold InverseControl;omega)
theorem inverse_code_1 : inverseProgram.code 1=.natural 77 1 2:=inverse_control_code 1 (by unfold InverseControl;omega)
theorem inverse_code_2 : inverseProgram.code 2=.natural 79 0 3:=inverse_control_code 2 (by unfold InverseControl;omega)
theorem inverse_code_3 : inverseProgram.code 3=.naturalArithmetic .add 48 64 76 4:=inverse_control_code 3 (by unfold InverseControl;omega)
theorem inverse_code_4 : inverseProgram.code 4=.naturalArithmetic .add 49 65 76 5:=inverse_control_code 4 (by unfold InverseControl;omega)
theorem inverse_code_5 : inverseProgram.code 5=.naturalArithmetic .add 50 66 76 6:=inverse_control_code 5 (by unfold InverseControl;omega)
theorem inverse_code_6 : inverseProgram.code 6=.naturalArithmetic .add 51 67 76 7:=inverse_control_code 6 (by unfold InverseControl;omega)
theorem inverse_code_7 : inverseProgram.code 7=.naturalArithmetic .add 52 69 76 100:=inverse_control_code 7 (by unfold InverseControl;omega)
theorem inverse_code_1601 : inverseProgram.code 1601=.naturalLess 63 77 1602 2090:=inverse_control_code 1601 (by unfold InverseControl;omega)
theorem inverse_code_1602 : inverseProgram.code 1602=.naturalArithmetic .add 32 64 76 1603:=inverse_control_code 1602 (by unfold InverseControl;omega)
theorem inverse_code_1603 : inverseProgram.code 1603=.naturalArithmetic .add 33 66 76 1604:=inverse_control_code 1603 (by unfold InverseControl;omega)
theorem inverse_code_1604 : inverseProgram.code 1604=.naturalArithmetic .add 34 67 76 1605:=inverse_control_code 1604 (by unfold InverseControl;omega)
theorem inverse_code_1605 : inverseProgram.code 1605=.naturalArithmetic .add 35 68 76 1700:=inverse_control_code 1605 (by unfold InverseControl;omega)
theorem inverse_code_2001 : inverseProgram.code 2001=.naturalArithmetic .add 79 47 76 2100:=inverse_control_code 2001 (by unfold InverseControl;omega)
theorem inverse_code_2090 : inverseProgram.code 2090=.natural 79 1 2100:=inverse_control_code 2090 (by unfold InverseControl;omega)
theorem inverse_code_2100 : inverseProgram.code 2100=.halt 0:=inverse_control_code 2100 (by unfold InverseControl;omega)

structure InverseContext (s : MachineState inverseProgram)
    (b width input rbase ubase xbase scratch : ℕ) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 64=width
  inputBase : s.naturals 65=input
  rBase : s.naturals 66=rbase
  uBase : s.naturals 67=ubase
  xBase : s.naturals 68=xbase
  scratchBase : s.naturals 69=scratch
  zero : s.naturals 76=0
  one : s.naturals 77=1
  flag : s.naturals 79=0

@[expose] def inverseInitialize (s : MachineState inverseProgram) : MachineState inverseProgram:=
  let n0:=Function.update s.naturals 76 0
  let n1:=Function.update n0 77 1
  let n2:=Function.update n1 79 0
  let n3:=Function.update n2 48 (s.naturals 64)
  let n4:=Function.update n3 49 (s.naturals 65)
  let n5:=Function.update n4 50 (s.naturals 66)
  let n6:=Function.update n5 51 (s.naturals 67)
  let n7:=Function.update n6 52 (s.naturals 69)
  {s with pc:=100,naturals:=n7}

theorem inverse_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom inverseProgram A tape s 8=inverseInitialize s := by
  apply inverse_state_ext
  all_goals simp [runFrom,transition,hpc,hs,inverse_code_0,inverse_code_1,inverse_code_2,
    inverse_code_3,inverse_code_4,inverse_code_5,inverse_code_6,inverse_code_7,
    inverseInitialize,naturalOperation]

theorem inverse_initialize_context (s : MachineState inverseProgram)
    (b width input rbase ubase xbase scratch : ℕ)
    (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 64=width) (hi : s.naturals 65=input)
    (hr : s.naturals 66=rbase) (hu : s.naturals 67=ubase)
    (hx : s.naturals 68=xbase) (ht : s.naturals 69=scratch) :
    InverseContext (inverseInitialize s) b width input rbase ubase xbase scratch := by
  constructor <;>simp [inverseInitialize,hs,hp,hw,hi,hr,hu,hx,ht]

@[expose] def inverseSolveStart (s : MachineState inverseProgram) : MachineState inverseProgram:=
  let n0:=Function.update s.naturals 32 (s.naturals 64)
  let n1:=Function.update n0 33 (s.naturals 66)
  let n2:=Function.update n1 34 (s.naturals 67)
  let n3:=Function.update n2 35 (s.naturals 68)
  {s with pc:=1700,naturals:=n3}

theorem inverse_solve_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (hpc : s.pc=1600) (hs : s.status=.running)
    (hf : s.naturals 63=0) (hz : s.naturals 76=0) (h1 : s.naturals 77=1) :
    runFrom inverseProgram A tape s 6=inverseSolveStart s := by
  apply inverse_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hf,hz,h1,inverse_factor_return_code,
    inverse_code_1601,inverse_code_1602,inverse_code_1603,inverse_code_1604,inverse_code_1605,
    inverseSolveStart,naturalOperation]

theorem inverse_solve_start_context (s : MachineState inverseProgram)
    (b width input rbase ubase xbase scratch : ℕ)
    (h : InverseContext s b width input rbase ubase xbase scratch) :
    InverseContext (inverseSolveStart s) b width input rbase ubase xbase scratch := by
  constructor <;>simp [inverseSolveStart,h.status,h.precision,h.order,h.inputBase,h.rBase,h.uBase,h.xBase,
    h.scratchBase,h.zero,h.one,h.flag]

@[expose] def inverseFinish (s : MachineState inverseProgram) : MachineState inverseProgram:=
  {s with pc:=2100,naturals:=Function.update s.naturals 79 (s.naturals 47)}

theorem inverse_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (hpc : s.pc=2000) (hs : s.status=.running)
    (hz : s.naturals 76=0) : runFrom inverseProgram A tape s 2=inverseFinish s := by
  apply inverse_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,inverse_solve_return_code,inverse_code_2001,
    inverseFinish,naturalOperation]

end SchurFormal.InverseQRVM
