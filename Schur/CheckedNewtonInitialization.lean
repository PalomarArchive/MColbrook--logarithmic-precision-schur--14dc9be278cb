module
public import Schur.CheckedNewtonControl
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[simp] theorem newton_program_reals : newtonProgram.realRegisters=64 := rfl
@[simp] theorem newton_program_naturals : newtonProgram.extraNaturals=125 := rfl
@[simp] theorem newton_half_literal : newtonProgram.constants 2=(1/2:ℚ) := rfl

theorem state_ext {s t : MachineState newtonProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def initialized (s : MachineState newtonProgram) (b : ℕ) :
    MachineState newtonProgram :=
  let count := 2*s.naturals 96*s.naturals 96
  {s with
    pc := 100
    reals := Function.update (Function.update (Function.update s.reals
      34 (roundBits b (1/2))) 0 (s.reals 32)) 1 (s.reals 33)
    naturals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s.naturals
        104 0) 105 1) 106 2) 103 0) 108 0) 107 count) 3 count) 4 (s.naturals 97)}

theorem initialize_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b : ℕ) (hpc : s.pc=0) (hs : s.status=.running)
    (hp : s.precision=some b) : runFrom newtonProgram A tape s 13=initialized s b := by
  apply state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,initialized,naturalOperation,
    Function.update_apply,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  all_goals funext r
  all_goals fin_cases r <;> simp [Function.update_apply]

theorem half_value (b : ℕ) (hb : 2 ≤ b) : realValue (roundBits b (1/2))=1/2 := by
  have hpow : (2:ℕ)^2 ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
  have hnum : (1:ℤ).natAbs < 2^b := by norm_num at hpow ⊢;omega
  have h := roundBits_exact_dyadic b hb (1:ℤ) (-1) hnum
  norm_num at h
  exact h

theorem initialized_context (s : MachineState newtonProgram) (b m ybase rbase ubase xbase scratch N : ℕ)
    (R : ℝ) (hb : 2 ≤ b) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hr : s.naturals 98=rbase) (hu : s.naturals 99=ubase)
    (hx : s.naturals 100=xbase) (hw : s.naturals 101=scratch) (hN : s.naturals 102=N)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4) :
    NewtonContext (initialized s b) b m ybase rbase ubase xbase scratch N R := by
  constructor <;> simp [initialized,Function.update_apply,Fin.ext_iff,hs,hp,hm,hy,hr,hu,hx,hw,hN,
    hlo,hhi]
  simpa only [one_div] using half_value b hb

theorem initialized_scan_inputs (s : MachineState newtonProgram) (b m ybase : ℕ) (R : ℝ)
    (hm : s.naturals 96=m) (hy : s.naturals 97=ybase)
    (hlo : realValue (s.reals 32)=-(R^100/4)) (hhi : realValue (s.reals 33)=R^100/4) :
    (initialized s b).naturals 3=2*m*m ∧ (initialized s b).naturals 4=ybase ∧
      realValue ((initialized s b).reals 0)=-(R^100/4) ∧
      realValue ((initialized s b).reals 1)=R^100/4 ∧
      (initialized s b).naturals 103=0 := by
  simp [initialized,Function.update_apply,hm,hy,hlo,hhi]

#print axioms state_ext
#print axioms initialize_steps
#print axioms half_value
#print axioms initialized_context
#print axioms initialized_scan_inputs
end SchurFormal.CheckedNewtonVM
