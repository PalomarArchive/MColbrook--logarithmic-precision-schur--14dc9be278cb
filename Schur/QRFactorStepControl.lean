module
public import Schur.QRFactorColumns
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000

@[expose] def factorColumnsStart (s : MachineState factorProgram) : MachineState factorProgram :=
  let nn := Function.update (Function.update (Function.update s.naturals 54 0) 55 0) 59 (s.naturals 50)
  {s with pc:=600,naturals:=nn}

theorem factor_columns_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=570) (hs : s.status=.running)
    (hflag : s.naturals 23=0) (hz : s.naturals 60=0) (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 5=factorColumnsStart s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hflag,hz,h1,factor_code_570,factor_code_571,
    factor_code_572,factor_code_573,factor_code_574,factorColumnsStart,naturalOperation]

@[expose] def factorColumnsSwitch (s : MachineState factorProgram) : MachineState factorProgram :=
  let nn := Function.update (Function.update (Function.update s.naturals 55 1) 54 0) 59 (s.naturals 51)
  {s with pc:=600,naturals:=nn}

theorem factor_columns_switch_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (width : ℕ)
    (hpc : s.pc=600) (hs : s.status=.running)
    (hm : s.naturals 48=width) (hcol : s.naturals 54=width)
    (hchoice : s.naturals 55=0) (hz : s.naturals 60=0) (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 5=factorColumnsSwitch s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hm,hcol,hchoice,hz,h1,factor_code_600,
    factor_code_1060,factor_code_1061,factor_code_1062,factor_code_1063,
    factorColumnsSwitch,naturalOperation]

@[expose] def factorColumnsExit (s : MachineState factorProgram) : MachineState factorProgram :=
  {s with pc:=1100}

theorem factor_columns_exit_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (width : ℕ)
    (hpc : s.pc=600) (hs : s.status=.running)
    (hm : s.naturals 48=width) (hcol : s.naturals 54=width)
    (hchoice : s.naturals 55=1) (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 2=factorColumnsExit s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hm,hcol,hchoice,h1,factor_code_600,
    factor_code_1060,factorColumnsExit]

@[expose] def factorMaskStart (s : MachineState factorProgram) : MachineState factorProgram :=
  let n0 := Function.update s.naturals 16 (s.naturals 48)
  let n1 := Function.update n0 17 (s.naturals 50)
  let n2 := Function.update n1 18 (s.naturals 58)
  let n3 := Function.update n2 19 (s.naturals 53+1)
  {s with pc:=1200,naturals:=n3}

theorem factor_mask_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=1100) (hs : s.status=.running)
    (hz : s.naturals 60=0) (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 4=factorMaskStart s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,factor_code_1100,factor_code_1101,
    factor_code_1102,factor_code_1103,factorMaskStart,naturalOperation]

@[expose] def factorStepFinish (s : MachineState factorProgram) : MachineState factorProgram :=
  {s with pc:=190,naturals:=Function.update s.naturals 53 (s.naturals 53+1)}

theorem factor_step_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=1350) (hs : s.status=.running)
    (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 2=factorStepFinish s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,h1,factor_code_1350,factor_code_1351,
    factorStepFinish,naturalOperation]

theorem factorColumnsStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorColumnsStart s) b width input rbase ubase scratch := by
  constructor <;> simp [factorColumnsStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorColumnsSwitch_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorColumnsSwitch s) b width input rbase ubase scratch := by
  constructor <;> simp [factorColumnsSwitch,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorColumnsExit_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorColumnsExit s) b width input rbase ubase scratch := by
  constructor <;> simp [factorColumnsExit,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorMaskStart_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorMaskStart s) b width input rbase ubase scratch := by
  constructor <;> simp [factorMaskStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

theorem factorStepFinish_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorStepFinish s) b width input rbase ubase scratch := by
  constructor <;> simp [factorStepFinish,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

end SchurFormal.QRFactorVM
