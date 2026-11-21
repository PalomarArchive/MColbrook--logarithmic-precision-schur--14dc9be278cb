module
public import Schur.CheckedNewtonInitialGuard
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def inverseStart (s : MachineState newtonProgram) : MachineState newtonProgram :=
  {s with
    pc:=200
    naturals:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 64 (s.naturals 96)) 65 (s.naturals 97))
        66 (s.naturals 98)) 67 (s.naturals 99)) 68 (s.naturals 100)) 69 (s.naturals 101)}

theorem inverse_start_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (h : NewtonReady s b m ybase rbase ubase xbase scratch N R j) (hj : j < N) :
    runFrom newtonProgram A tape s 8=inverseStart s := by
  have hcmp : s.naturals 103 < s.naturals 102 := by rw [h.iteration,h.context.count];exact hj
  apply state_ext
  all_goals simp [runFrom,transition,h.pc,h.context.status,h.context.zero,hcmp,
    inverseStart,naturalOperation]

theorem inverse_start_context (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    NewtonContext (inverseStart s) b m ybase rbase ubase xbase scratch N R := by
  constructor <;> simp [inverseStart,Function.update_apply,Fin.ext_iff,h.status,h.precision,h.order,
    h.yBase,h.rBase,h.uBase,h.xBase,h.scratchBase,h.count,h.zero,h.one,h.two,h.entries,h.flag,
    h.lower,h.upper,h.half]

theorem inverse_start_inputs (s : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (h : NewtonContext s b m ybase rbase ubase xbase scratch N R) :
    (inverseStart s).naturals 64=m ∧ (inverseStart s).naturals 65=ybase ∧
      (inverseStart s).naturals 66=rbase ∧ (inverseStart s).naturals 67=ubase ∧
      (inverseStart s).naturals 68=xbase ∧ (inverseStart s).naturals 69=scratch ∧
      (inverseStart s).naturals 103=s.naturals 103 := by
  simp [inverseStart,Function.update_apply,h.order,h.yBase,h.rBase,h.uBase,h.xBase,h.scratchBase]

theorem inverse_start_naturals (s : MachineState newtonProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M) : ∀r,(inverseStart s).naturals r ≤ M := by
  intro r
  simp only [inverseStart,Function.update_apply]
  split_ifs <;> exact hNat _

#print axioms inverse_start_steps
#print axioms inverse_start_context
#print axioms inverse_start_inputs
#print axioms inverse_start_naturals
end SchurFormal.CheckedNewtonVM
