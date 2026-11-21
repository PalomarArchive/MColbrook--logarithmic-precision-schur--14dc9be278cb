module
public import Schur.CheckedNewtonInverseGuards
public import Schur.CheckedNewtonArithmeticStage
public import Schur.CheckedNewtonSourceOrbit
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.ActualSignIteration
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

structure NewtonStepResult (s t : MachineState newtonProgram)
    (b m ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Prop where
  ready : NewtonReady t b m ybase rbase ubase xbase scratch N R (j+1)
  bits : t.usedBits=s.usedBits
  yMatrix : factorMemoryMatrix m t.memory ybase=Z
  memoryBelow : ∀a,a<ybase→t.memory a=s.memory a

theorem newton_step_return {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (j : ℕ) (Y Z : Matrix (Fin m) (Fin m) ℂ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (hY : factorMemoryMatrix m s.memory ybase=Y) (hstep : checkedNewtonStep b R Y=some Z) :
    ∃steps,steps≤16384*(m+1)^3 ∧
      NewtonStepResult s (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R j Z := by
  have info := checkedNewtonStep_some_info b hb hsmall R Y Z hstep
  obtain ⟨tg,htg,g⟩ := inverse_guards_return A tape s b ybase rbase ubase xbase scratch N R j Y
    hb hm hj hyr hru hus hux hsmall info.2.1
    ((leftTransform_magnitude_iff b R Y).mpr info.2.2.1) info.2.2.2.1 info.2.2.2.2.1 ready hY
  let p := runFrom newtonProgram A tape s tg
  obtain ⟨ta,hta,a⟩ := arithmetic_stage_return A tape p b ybase rbase ubase xbase scratch N R Y
    g.context g.storage g.pc g.flag (by omega) g.yMatrix g.xMatrix
  let q := runFrom newtonProgram A tape p ta
  have prepY : runFrom newtonProgram A tape q 6=scanStart q 180 ybase := by
    have he : q.naturals 97=ybase := a.context.yBase
    simpa only [he] using half_to_scanY A tape q a.pc a.context.status a.context.zero
  obtain ⟨ty,hty,y⟩ := accepted_scan_phase A tape q .y ybase 6 b ybase rbase ubase xbase scratch N R
    (roundedNewtonStep b Y) a.context a.storage prepY a.yMatrix info.2.2.2.2.2
  let z := runFrom newtonProgram A tape q ty
  have hz := scanY_to_next A tape z y.pc y.context.status y.context.zero y.context.one y.flag
  let out := nextIteration z
  have hRun : runFrom newtonProgram A tape s (tg+ta+ty+3)=out := by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,hz]
  have outStorage : StorageInvariant out := by
    rw [←hRun]
    exact runFrom_storageInvariant _ A tape s ready.storage _
  refine ⟨tg+ta+ty+3,?_,?_⟩
  · have hp := Nat.zero_le (m*m*m)
    nlinarith only [htg,hta,hty,hp,Nat.zero_le (m*m),Nat.zero_le m]
  · rw [hRun]
    refine ⟨⟨next_iteration_context z b m ybase rbase ubase xbase scratch N R y.context,
      outStorage,rfl,?_⟩,y.bits.trans (a.bits.trans g.bits),?_,?_⟩
    · change z.naturals 103+1=j+1
      rw [y.iteration,a.iteration,g.iteration]
    · change factorMemoryMatrix m z.memory ybase=Z
      rw [y.memory,a.yMatrix,info.1]
    · intro k hk
      change z.memory k=s.memory k
      rw [y.memory,a.memory k (Or.inl hk)]
      exact g.memoryBelow k (by omega)

#print axioms newton_step_return
end SchurFormal.CheckedNewtonVM

