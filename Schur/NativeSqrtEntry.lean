module
public import Schur.NativeSqrtExecution
public section
namespace SchurFormal.NativeSqrt
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem sqrt_entry_return_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u : ℕ) (hu0 : 0 < u)
    (hpc : s.pc = 0) (hs : s.status = .running) (hu : s.naturals 3 = u) :
    ∃ k : ℕ, k ≤ Nat.log2 u+1 ∧
      (runFrom sqrtProgram A tape s (8*k+7)).status = .running ∧
      (runFrom sqrtProgram A tape s (8*k+7)).pc = 14 ∧
      (runFrom sqrtProgram A tape s (8*k+7)).naturals 5 = SelectorVM.ceilingSqrt u ∧
      ∀ i < 8*k+7, (runFrom sqrtProgram A tape s i).pc ≠ 14 := by
  obtain ⟨k,final,hk,hr,hstatus,hreturn,hvalue,hmem,hprec,hbits⟩ :=
    sqrt_evaluate_entry A tape s u hu0 hpc hs hu
  have hrun : (runFrom sqrtProgram A tape s (8*k+7)).status = .running := by
    rw [hr]
    exact hstatus
  refine ⟨k,hk,hrun,by rw [hr]; exact hreturn,by rw [hr]; exact hvalue,?_⟩
  exact runFrom_prefix_avoids_halt A tape s (8*k+7) hrun 14 5 rfl

theorem sqrt_halt_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram)
    (hs : s.status = .running) (hp : s.pc = 14) :
    (transition sqrtProgram A tape s).status = .halted (s.naturals 5) := by
  have hcode : sqrtProgram.code s.pc = .halt 5 := by rw [hp]; rfl
  simp only [transition,hs,hcode]

theorem sqrt_entry_halts {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u : ℕ) (hu0 : 0 < u)
    (hpc : s.pc = 0) (hs : s.status = .running) (hu : s.naturals 3 = u) :
    ∃ steps : ℕ, steps ≤ 8*Nat.log2 u+16 ∧
      (runFrom sqrtProgram A tape s steps).status = .halted (SelectorVM.ceilingSqrt u) := by
  obtain ⟨k,hk,hstatus,hreturn,hvalue,hactive⟩ :=
    sqrt_entry_return_active A tape s u hu0 hpc hs hu
  refine ⟨8*k+8,by omega,?_⟩
  change (transition sqrtProgram A tape (runFrom sqrtProgram A tape s (8*k+7))).status = _
  have hhalt := sqrt_halt_step A tape
    (runFrom sqrtProgram A tape s (8*k+7)) hstatus hreturn
  rw [hvalue] at hhalt
  exact hhalt


theorem sqrt_entry_no_random_bits {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u : ℕ) (hu0 : 0 < u)
    (hpc : s.pc = 0) (hs : s.status = .running) (hu : s.naturals 3 = u) :
    ∃ k : ℕ, k ≤ Nat.log2 u+1 ∧
      (runFrom sqrtProgram A tape s (8*k+7)).usedBits = s.usedBits ∧
      (runFrom sqrtProgram A tape s (8*k+7)).precision = s.precision ∧
      (runFrom sqrtProgram A tape s (8*k+7)).memory = s.memory := by
  obtain ⟨k,final,hk,hr,hstatus,hreturn,hvalue,hmem,hprec,hbits⟩ :=
    sqrt_evaluate_entry A tape s u hu0 hpc hs hu
  refine ⟨k,hk,?_,?_,?_⟩ <;> rw [hr]
  · exact hbits
  · exact hprec
  · exact hmem

end SchurFormal.NativeSqrt
