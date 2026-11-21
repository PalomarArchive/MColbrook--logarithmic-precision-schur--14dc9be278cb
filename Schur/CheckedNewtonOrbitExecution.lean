module
public import Schur.CheckedNewtonStepExecution
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.ActualSignIteration
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure NewtonOrbitResult (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Prop where
  context : NewtonContext t b m ybase rbase ubase xbase scratch N R
  storage : StorageInvariant t
  pc : t.pc=2499
  iteration : t.naturals 103=N
  bits : t.usedBits=s.usedBits
  yMatrix : factorMemoryMatrix m t.memory ybase=Z
  memoryBelow : ∀a,a<ybase→t.memory a=s.memory a

theorem newton_orbit_remaining_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (j k : ℕ) (Y Z : Matrix (Fin m) (Fin m) ℂ)
    (hb : 2≤b) (hm : 1≤m) (hjk : j+k=N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (hY : factorMemoryMatrix m s.memory ybase=Y) (hSafe : matrixMagnitudeSafe R Y)
    (horbit : checkedNewtonOrbit b R Y k=some Z) :
    ∃steps,steps≤k*(16384*(m+1)^3)+1 ∧
      NewtonOrbitResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R Z := by
  induction k generalizing s j Y with
  | zero =>
    have hj : j=N := by omega
    have hZ : Y=Z := by simpa [checkedNewtonOrbit,guardedMatrix,hSafe] using horbit
    have hRun := loop_complete A tape s b m ybase rbase ubase xbase scratch N R j ready (by omega)
    refine ⟨1,by simp,?_⟩
    rw [hRun]
    refine ⟨context_pc s 2499 b m ybase rbase ubase xbase scratch N R ready.context,
      ?_,rfl,ready.iteration.trans hj,rfl,hY.trans hZ,?_⟩
    · rw [←hRun]
      exact runFrom_storageInvariant _ A tape s ready.storage _
    · intro a ha; rfl
  | succ k ih =>
    obtain ⟨first,hfirst,hrest⟩ := checkedNewtonOrbit_first_some b R Y Z k hSafe horbit
    obtain ⟨ts,hts,step⟩ := newton_step_return A tape s b ybase rbase ubase xbase scratch N R j Y first
      hb hm (by omega) hyr hru hus hux hsmall ready hY hfirst
    let p := runFrom newtonProgram A tape s ts
    obtain ⟨tr,htr,rest⟩ := ih p (j+1) first (by omega) step.ready step.yMatrix
      (checkedNewtonStep_output_safe b R Y first hfirst) hrest
    have hRun : runFrom newtonProgram A tape s (ts+tr)=runFrom newtonProgram A tape p tr := by
      rw [Operational.runFrom_add]
    refine ⟨ts+tr,?_,?_⟩
    · calc
        ts+tr≤16384*(m+1)^3+(k*(16384*(m+1)^3)+1) := Nat.add_le_add hts htr
        _=(k+1)*(16384*(m+1)^3)+1 := by ring
    · rw [hRun]
      refine ⟨rest.context,rest.storage,rest.pc,rest.iteration,rest.bits.trans step.bits,
        rest.yMatrix,?_⟩
      intro a ha
      exact (rest.memoryBelow a ha).trans (step.memoryBelow a ha)

#print axioms newton_orbit_remaining_return
end SchurFormal.CheckedNewtonVM
