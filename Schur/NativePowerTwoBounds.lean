module
public import Schur.NativePowerTwo

public section
namespace SchurFormal.PowerTwoVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem power_initialize_nat_bound (s : MachineState powerProgram) (M : ℕ)
    (hM : ∀ r, s.naturals r ≤ M) (h2 : 2 ≤ M) :
    ∀ r, (powerInitialize s).naturals r ≤ M := by
  intro r
  simp only [powerInitialize, Function.update_apply]
  split_ifs <;> first | exact hM _ | omega

theorem power_after_nat_bound (s : MachineState powerProgram) (width M k : ℕ)
    (h : PowerReady s width 0 1) (hM : ∀ r, s.naturals r ≤ M)
    (hw : width ≤ M) (hp : 2 ^ width ≤ M) (hk : k ≤ width) :
    ∀ r, (powerAfter 0 1 s k).naturals r ≤ M := by
  intro r
  have hr := power_after_ready s width 0 1 h k
  by_cases h4 : r = 4
  · subst r
    simpa using hr.index ▸ (show 0+k ≤ M by omega)
  by_cases h5 : r = 5
  · subst r
    rw [hr.power]
    simpa only [one_mul] using (Nat.pow_le_pow_right (by omega : 0 < 2) hk).trans hp
  · rw [(power_after_frame 0 1 s k).2.2.2.2 r h4 h5]
    exact hM r

theorem power_loop_prefix_nat_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width M t : ℕ)
    (h : PowerReady s width 0 1) (hM : ∀ r, s.naturals r ≤ M)
    (hw : width ≤ M) (hp : 2 ^ width ≤ M) (ht : t ≤ 3*width+1) :
    ∀ r, (runFrom powerProgram A tape s t).naturals r ≤ M := by
  let k := t / 3
  let j := t % 3
  have hj : j < 3 := Nat.mod_lt t (by omega)
  have hdecomp : t = 3*k+j := by dsimp [k,j]; omega
  have hk : k ≤ width := by omega
  have hrun : runFrom powerProgram A tape s t =
      runFrom powerProgram A tape (powerAfter 0 1 s k) j := by
    rw [hdecomp, runFrom_add, power_loop_steps A tape s width 0 1 k h (by omega)]
  rw [hrun]
  have hready := power_after_ready s width 0 1 h k
  have hb := power_after_nat_bound s width M k h hM hw hp hk
  have hidx : (powerAfter 0 1 s k).naturals 4 = k := by simpa using hready.index
  have hpw : (powerAfter 0 1 s k).naturals 5 = 2^k := by simpa using hready.power
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with hj0 | hj1 | hj2
  · simpa only [hj0,runFrom] using hb
  · intro r
    simpa [hj1,runFrom,transition,powerProgram,hready.pc,hready.status,
      hready.width,hidx] using hb r
  · have hklt : k < width := by omega
    have hnext : 2^(k+1) ≤ M :=
      (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k+1 ≤ width)).trans hp
    intro r
    simp [hj2,runFrom,transition,powerProgram,hready.pc,hready.status,
      hready.width,hidx,hklt,hpw,hready.two,naturalOperation,Function.update_apply]
    split_ifs
    · simpa only [pow_succ] using hnext
    · exact hb r

theorem power_entry_prefix_nat_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width M t : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hwidth : s.naturals 3 = width) (hM : ∀ r, s.naturals r ≤ M)
    (h2 : 2 ≤ M) (hw : width ≤ M) (hp : 2^width ≤ M)
    (ht : t ≤ 3*width+5) :
    ∀ r, (runFrom powerProgram A tape s t).naturals r ≤ M := by
  by_cases hsmall : t < 4
  · interval_cases t <;> intro r
    all_goals simp [runFrom,transition,powerProgram,hpc,hs,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | omega)
  · have ht4 : 4 ≤ t := by omega
    have hrun : runFrom powerProgram A tape s t =
        runFrom powerProgram A tape (powerInitialize s) (t-4) := by
      nth_rw 1 [show t = 4+(t-4) by omega]
      rw [runFrom_add,power_initialize_steps A tape s hpc hs]
    rw [hrun]
    exact power_loop_prefix_nat_bound A tape (powerInitialize s) width M (t-4)
      (power_initialize_ready s width hs hwidth)
      (power_initialize_nat_bound s M hM h2) hw hp (by omega)

#print axioms power_initialize_nat_bound
#print axioms power_after_nat_bound
#print axioms power_loop_prefix_nat_bound
#print axioms power_entry_prefix_nat_bound
end SchurFormal.PowerTwoVM
