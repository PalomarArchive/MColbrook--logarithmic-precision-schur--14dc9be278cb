module
public import Schur.RandomWordBounds
public import Schur.SamplerOddBounds
public import Schur.SamplerTaylorBounds
public section
namespace SchurFormal
open Operational RandomWordVM SamplerOddVM SamplerTaylorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem RandomWordVM.word_entry_return_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (start m b M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hm : s.naturals 3=m)
    (hused : s.usedBits=start) (hcap : start+m≤cap)
    (hb : 2≤b) (hp : s.precision=some b)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hpow : 2^m≤M) :
    ∀r,(runFrom wordProgram A tape s (5*m+10)).naturals r≤M := by
  rw [word_sample_return_steps A tape s start m b hpc hs hm hused hcap hb hp]
  exact word_after_naturals tape start m m M (wordInitialize s)
    (word_initialize_ready s m hs hm) (word_initialize_naturals s M hM hNat)
    le_rfl (by simpa only [hm] using hNat 3) hpow

theorem SamplerOddVM.odd_entry_return_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hmodeReg : s.naturals 9=mode)
    (hmode : mode≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) :
    ∀r,(runFrom oddProgram A tape s (11*J+6)).naturals r≤M := by
  rw [odd_return_from_entry A tape s b hb J mode hpc hs hp hJ hmodeReg]
  exact odd_after_naturals (oddInitialize s b) b mode 0 J J M
    (odd_initialize_naturals s b M hM hNat) (by omega) hmode hbudget

theorem SamplerTaylorVM.taylor_iteration_sharp_naturals (s : MachineState taylorProgram)
    (b offset j J M : ℕ) (h : ∀r,s.naturals r≤M)
    (hj : j<J) (hoffset : offset≤1) (hbudget : (2*J+4)^2≤M) :
    ∀r,(taylorIteration s b offset j).naturals r≤M := by
  have ha:2*j+offset+1≤2*J+4:=by omega
  have ha1:2*j+offset+1+1≤2*J+4:=by omega
  have hprod:(2*j+offset+1)*(2*j+offset+1+1)≤M:=by
    have hprod0 : (2*j+offset+1)*(2*j+offset+1+1) <= (2*J+4)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul ha ha1
    exact hprod0.trans hbudget
  have hlinear:2*J+4≤M:=
    (Nat.le_self_pow (by decide) (2*J+4)).trans hbudget
  intro r
  simp only [taylorIteration,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem SamplerTaylorVM.taylor_after_sharp_naturals (s : MachineState taylorProgram)
    (b offset j k J M : ℕ) (h : ∀r,s.naturals r≤M)
    (hbound : j+k≤J) (hoffset : offset≤1) (hbudget : (2*J+4)^2≤M) :
    ∀r,(taylorAfter b offset j s k).naturals r≤M := by
  revert hbound
  induction k with
  | zero=>intro _;exact h
  | succ k ih=>
    intro hbound
    exact taylor_iteration_sharp_naturals (taylorAfter b offset j s k) b offset
      (j+k) J M (ih (by omega)) (by omega) hoffset hbudget

theorem SamplerTaylorVM.taylor_entry_return_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hoffsetReg : s.naturals 7=offset)
    (hoffset : offset≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : (2*J+4)^2≤M) :
    ∀r,(runFrom taylorProgram A tape s (12*J+6)).naturals r≤M := by
  rw [taylor_return_from_entry A tape s b hb J offset hpc hs hp hJ hoffsetReg]
  exact taylor_after_sharp_naturals (taylorInitialize s b) b offset 0 J J M
    (taylor_initialize_naturals s b M hM hNat) (by omega) hoffset hbudget

end SchurFormal
