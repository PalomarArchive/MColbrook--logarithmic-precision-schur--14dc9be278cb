module
public import Schur.CheckedNewtonInitialGuard
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def addStart (s : MachineState newtonProgram) : MachineState newtonProgram :=
  {s with
    pc:=2400
    naturals:=Function.update (Function.update (Function.update (Function.update s.naturals
      3 (s.naturals 107)) 4 (s.naturals 97)) 5 (s.naturals 100)) 6 (s.naturals 97)}

@[expose] def halfStart (s : MachineState newtonProgram) : MachineState newtonProgram :=
  {s with
    pc:=2430
    reals:=Function.update s.reals 1 (s.reals 34)
    naturals:=Function.update (Function.update (Function.update (Function.update s.naturals
      3 (s.naturals 107)) 4 (s.naturals 97)) 5 0) 6 (s.naturals 97)}

@[expose] def nextIteration (s : MachineState newtonProgram) : MachineState newtonProgram :=
  {s with pc:=14,naturals:=Function.update s.naturals 103 (s.naturals 103+1)}

theorem scanX_to_add {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=172) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hflag : s.naturals 9=0) :
    runFrom newtonProgram A tape s 7=addStart s := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,scanX_return,addStart,naturalOperation]

theorem add_to_half {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=2418) (hs : s.status=.running)
    (hz : s.naturals 104=0) :
    runFrom newtonProgram A tape s 7=halfStart s := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,addBlock_return,halfStart,naturalOperation]

theorem scanY_to_next {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (hpc : s.pc=192) (hs : s.status=.running)
    (hz : s.naturals 104=0) (hone : s.naturals 105=1) (hflag : s.naturals 9=0) :
    runFrom newtonProgram A tape s 3=nextIteration s := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hone,hflag,scanY_return,nextIteration,naturalOperation]

theorem loop_complete {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (h : NewtonReady s b m ybase rbase ubase xbase scratch N R j) (hj : N ≤ j) :
    runFrom newtonProgram A tape s 1={s with pc:=2499} := by
  have hcmp : ¬s.naturals 103 < s.naturals 102 := by rw [h.iteration,h.context.count];omega
  simp [runFrom,transition,h.pc,h.context.status,hcmp]

theorem add_start_context (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    NewtonContext (addStart s) b m ybase rbase ubase xbase scratch N R := by
  constructor <;> simp [addStart,Function.update_apply,Fin.ext_iff,h.status,h.precision,h.order,
    h.yBase,h.rBase,h.uBase,h.xBase,h.scratchBase,h.count,h.zero,h.one,h.two,h.entries,h.flag,
    h.lower,h.upper,h.half]

theorem half_start_context (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    NewtonContext (halfStart s) b m ybase rbase ubase xbase scratch N R := by
  constructor <;> simp [halfStart,Function.update_apply,Fin.ext_iff,h.status,h.precision,h.order,
    h.yBase,h.rBase,h.uBase,h.xBase,h.scratchBase,h.count,h.zero,h.one,h.two,h.entries,h.flag,
    h.lower,h.upper,h.half]

theorem next_iteration_context (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    NewtonContext (nextIteration s) b m ybase rbase ubase xbase scratch N R := by
  constructor <;> simp [nextIteration,Function.update_apply,Fin.ext_iff,h.status,h.precision,h.order,
    h.yBase,h.rBase,h.uBase,h.xBase,h.scratchBase,h.count,h.zero,h.one,h.two,h.entries,h.flag,
    h.lower,h.upper,h.half]

theorem arithmetic_start_inputs (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    (addStart s).naturals 3=2*m*m ∧ (addStart s).naturals 4=ybase ∧
      (addStart s).naturals 5=xbase ∧ (addStart s).naturals 6=ybase ∧
      (halfStart s).naturals 3=2*m*m ∧ (halfStart s).naturals 4=ybase ∧
      (halfStart s).naturals 5=0 ∧ (halfStart s).naturals 6=ybase ∧
      realValue ((halfStart s).reals 1)=1/2 := by
  simp [addStart,halfStart,Function.update_apply,h.entries,h.yBase,h.xBase,h.half]

theorem arithmetic_start_naturals (s : MachineState newtonProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M) :
    (∀r,(addStart s).naturals r ≤ M) ∧ (∀r,(halfStart s).naturals r ≤ M) := by
  constructor <;> intro r
  all_goals simp only [addStart,halfStart,Function.update_apply]
  all_goals split_ifs <;> first | exact hNat _ | omega

#print axioms scanX_to_add
#print axioms add_to_half
#print axioms scanY_to_next
#print axioms loop_complete
#print axioms add_start_context
#print axioms half_start_context
#print axioms next_iteration_context
#print axioms arithmetic_start_inputs
#print axioms arithmetic_start_naturals
end SchurFormal.CheckedNewtonVM
