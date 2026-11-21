module
public import Schur.CheckedNewtonInitialGuard
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def scanStart (s : MachineState newtonProgram) (pc : Fin 2500) (base : ℕ) :
    MachineState newtonProgram :=
  {s with
    pc:=pc
    reals:=Function.update (Function.update s.reals 0 (s.reals 32)) 1 (s.reals 33)
    naturals:=Function.update (Function.update s.naturals 3 (s.naturals 107)) 4 base}

theorem scan_start_context (s : MachineState newtonProgram) (pc : Fin 2500) (base : ℕ)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    NewtonContext (scanStart s pc base) b m ybase rbase ubase xbase scratch N R := by
  constructor <;> simp [scanStart,Function.update_apply,Fin.ext_iff,h.status,h.precision,h.order,
    h.yBase,h.rBase,h.uBase,h.xBase,h.scratchBase,h.count,h.zero,h.one,h.two,h.entries,h.flag,
    h.lower,h.upper,h.half]

theorem scan_start_inputs (s : MachineState newtonProgram) (pc : Fin 2500) (base : ℕ)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    (scanStart s pc base).naturals 3=2*m*m ∧ (scanStart s pc base).naturals 4=base ∧
      realValue ((scanStart s pc base).reals 0)=-(R^100/4) ∧
      realValue ((scanStart s pc base).reals 1)=R^100/4 ∧
      (scanStart s pc base).naturals 103=s.naturals 103 := by
  simp [scanStart,Function.update_apply,h.entries,h.lower,h.upper]

theorem inverse_to_scanU {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=2300) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hflag : s.naturals 79=0) :
    runFrom newtonProgram A tape s 7=scanStart s 120 (s.naturals 99) := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,inverseBlock_return,scanStart,naturalOperation]

theorem scanU_to_scanR {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=132) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hflag : s.naturals 9=0) :
    runFrom newtonProgram A tape s 7=scanStart s 140 (s.naturals 98) := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,scanU_return,scanStart,naturalOperation]

theorem scanR_to_scanX {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=152) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hflag : s.naturals 9=0) :
    runFrom newtonProgram A tape s 7=scanStart s 160 (s.naturals 100) := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,scanR_return,scanStart,naturalOperation]

theorem half_to_scanY {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=2448) (hs : s.status=.running)
    (hz : s.naturals 104=0) :
    runFrom newtonProgram A tape s 6=scanStart s 180 (s.naturals 97) := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,halfBlock_return,scanStart,naturalOperation]

theorem scan_start_naturals (s : MachineState newtonProgram) (pc : Fin 2500) (base M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M) (hbase : base ≤ M) :
    ∀r,(scanStart s pc base).naturals r ≤ M := by
  intro r
  simp only [scanStart,Function.update_apply]
  split_ifs <;> first | exact hNat _ | exact hbase

inductive GuardPhase where
  | inverse | u | r | x | y

@[expose] def guardReturn : GuardPhase→Fin 2500
  | .inverse=>2300 | .u=>132 | .r=>152 | .x=>172 | .y=>192
@[expose] def guardFlag : GuardPhase→Fin (newtonProgram.extraNaturals+3)
  | .inverse=>79 | _=>9

theorem guard_rejected_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (phase : GuardPhase)
    (hpc : s.pc=guardReturn phase) (hs : s.status=.running) (hz : s.naturals 104=0)
    (hflag : s.naturals (guardFlag phase) ≠ 0) :
    runFrom newtonProgram A tape s 3=rejected s := by
  cases phase <;> simp only [guardReturn,guardFlag] at hpc hflag
  all_goals apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,inverseBlock_return,scanU_return,
    scanR_return,scanX_return,scanY_return,rejected]

#print axioms scan_start_context
#print axioms scan_start_inputs
#print axioms inverse_to_scanU
#print axioms scanU_to_scanR
#print axioms scanR_to_scanX
#print axioms half_to_scanY
#print axioms scan_start_naturals
#print axioms guard_rejected_steps
end SchurFormal.CheckedNewtonVM
