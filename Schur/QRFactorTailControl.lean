module
public import Schur.QRFactorInitialControl
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000

@[expose] def factorColumnConfig (width rbase scratch k : ℕ) : Config :=
  ⟨width,1,rbase,scratch,width,1,0,k,0,0⟩

@[expose] def factorColumnStart (s : MachineState factorProgram) : MachineState factorProgram :=
  let n0 := Function.update s.naturals 3 (s.naturals 48)
  let n1 := Function.update n0 4 1
  let n2 := Function.update n1 5 (s.naturals 50)
  let n3 := Function.update n2 6 (s.naturals 56)
  let n4 := Function.update n3 7 (s.naturals 48)
  let n5 := Function.update n4 8 1
  let n6 := Function.update n5 9 0
  let n7 := Function.update n6 10 (s.naturals 53)
  let n8 := Function.update n7 11 0
  let n9 := Function.update n8 12 0
  {s with pc:=220,naturals:=n9}

theorem factor_column_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (width k : ℕ)
    (hpc : s.pc=190) (hs : s.status=.running)
    (hm : s.naturals 48=width) (hk : s.naturals 53=k) (hlt : k<width)
    (hz : s.naturals 60=0) (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 11=factorColumnStart s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hm,hk,hlt,hz,h1,factor_code_190,
    factor_code_191,factor_code_192,factor_code_193,factor_code_194,factor_code_195,
    factor_code_196,factor_code_197,factor_code_198,factor_code_199,factor_code_200,
    factorColumnStart,naturalOperation]

@[expose] noncomputable def factorTailStart (s : MachineState factorProgram) (b : ℕ) :
    MachineState factorProgram :=
  let nn := Function.update (Function.update s.naturals 3 (s.naturals 53*2)) 4 (s.naturals 56)
  {s with pc:=280,naturals:=nn,reals:=Function.update s.reals 0 (roundBits b 0)}

theorem factor_tail_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b : ℕ)
    (hpc : s.pc=260) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 60=0) (h2 : s.naturals 62=2) :
    runFrom factorProgram A tape s 4=factorTailStart s b := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hz,h2,factor_code_260,factor_code_261,
    factor_code_262,factor_code_263,factorTailStart,naturalOperation,factor_constant_0]

@[expose] def factorUnitStart (s : MachineState factorProgram) : MachineState factorProgram :=
  let n0 := Function.update s.naturals 16 (s.naturals 48)
  let n1 := Function.update n0 17 (s.naturals 56)
  let n2 := Function.update n1 18 (s.naturals 57)
  let n3 := Function.update n2 19 (s.naturals 53)
  {s with pc:=320,naturals:=n3}

theorem factor_unit_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=290) (hs : s.status=.running)
    (hz : s.naturals 60=0) :
    runFrom factorProgram A tape s 5=factorUnitStart s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,factor_code_290,factor_code_291,
    factor_code_292,factor_code_293,factor_code_294,factorUnitStart,naturalOperation]

theorem factorColumnStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorColumnStart s) b width input rbase ubase scratch := by
  constructor <;> simp [factorColumnStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorTailStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorTailStart s b) b width input rbase ubase scratch := by
  constructor <;> simp [factorTailStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorUnitStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorUnitStart s) b width input rbase ubase scratch := by
  constructor <;> simp [factorUnitStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

end SchurFormal.QRFactorVM
