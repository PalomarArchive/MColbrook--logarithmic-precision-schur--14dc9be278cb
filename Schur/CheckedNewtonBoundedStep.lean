module
public import Schur.CheckedNewtonAllPathStep
public import Schur.CheckedNewtonInverseBoundedGuards
public import Schur.CheckedNewtonArithmeticBoundedPhase
public import Schur.CheckedNewtonGenericArithmetic
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem newton_step_all_paths_bounded {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ) (j : ℕ)
    (hb : 2≤b) (hm : 1≤m) (hj : j<N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hYcap : ybase+2*m*m+1≤M) (hRcap : rbase+2*m*m+1≤M)
    (hUcap : ubase+2*m*m+1≤M) (hXcap : xbase+2*m*m+1≤M)
    (hroom : QRApplyVM.applyWorkspaceEnd m (factorApplyWork m scratch)+1≤M) :
    ∃steps,steps≤32768*(m+1)^3 ∧
      (∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→(runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      (NewtonReady (runFrom newtonProgram A tape s steps)
        b m ybase rbase ubase xbase scratch N R (j+1) ∧
       (runFrom newtonProgram A tape s steps).usedBits=s.usedBits ∨
       NewtonExceptional s (runFrom newtonProgram A tape s steps)) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M^(2^64)) := by
  obtain ⟨tg,htg,mg,g,gNat,gThrough⟩ := inverse_guards_all_paths_bounded A tape s b ybase rbase ubase xbase scratch N R j
    hb hm hj hyr hru hus hux hsmall ready M hM hNat hRcap hUcap hXcap hroom
  let p := runFrom newtonProgram A tape s tg
  rcases g with g|bad
  · let Y := factorMemoryMatrix m p.memory ybase
    let X := factorMemoryMatrix m p.memory xbase
    obtain ⟨ta,hta,a,aNat,aThrough⟩ := generic_arithmetic_stage_return_bounded A tape p b ybase rbase ubase xbase scratch N R
      Y X g.context g.storage g.pc g.flag (by omega) rfl rfl M hM gNat hYcap hXcap
    let q := runFrom newtonProgram A tape p ta
    have prepY : runFrom newtonProgram A tape q 6=scanStart q 180 ybase := by
      have he : q.naturals 97=ybase := a.context.yBase
      simpa only [he] using half_to_scanY A tape q a.pc a.context.status a.context.zero
    let Z := roundMatrix b ((1/2:ℂ) • roundedMatrixAdd b Y X)
    obtain ⟨ty,hty,my,cy,y,yNat,yThrough⟩ := scan_guard_return_bounded A tape q .y .y rfl rfl ybase 6
      b ybase rbase ubase xbase scratch N R Z a.context a.storage prepY a.yMatrix M hM aNat hYcap (by decide)
    let z := runFrom newtonProgram A tape q ty
    have hzRun : runFrom newtonProgram A tape s (tg+ta+ty)=z := by
      rw [Operational.runFrom_add,Operational.runFrom_add]
    have qRun : runFrom newtonProgram A tape s (tg+ta)=q:=Operational.runFrom_add A tape s tg ta
    have qThrough:=prefix_naturals_append A tape s p tg ta (M^(2^64)) rfl gThrough aThrough
    have zThrough:=prefix_naturals_append A tape s q (tg+ta) ty (M^(2^64)) qRun qThrough yThrough
    by_cases hSafe : matrixMagnitudeSafe R Z
    · have y : AcceptedScanResult q z b m ybase rbase ubase xbase scratch N R .y := by
        simpa only [hSafe,ite_true] using y
      have hn := scanY_to_next A tape z y.pc y.context.status y.context.zero y.context.one y.flag
      have hRun : runFrom newtonProgram A tape s (tg+ta+ty+3)=nextIteration z := by
        rw [Operational.runFrom_add,hzRun,hn]
      refine ⟨tg+ta+ty+3,?_,?_,?_,?_,?_⟩
      · nlinarith only [htg,hta,hty,Nat.zero_le m,Nat.zero_le (m*m),Nat.zero_le (m*m*m)]
      · rw [hRun]
        intro k hk
        change z.memory k=s.memory k
        rw [my,a.memory k hk.1]
        exact mg k hk
      · rw [hRun]
        refine Or.inl ⟨⟨next_iteration_context z b m ybase rbase ubase xbase scratch N R y.context,
          ?_,rfl,?_⟩,y.bits.trans (a.bits.trans g.bits)⟩
        · rw [←hRun]
          exact runFrom_storageInvariant _ A tape s ready.storage _
        · change z.naturals 103+1=j+1
          rw [y.iteration,a.iteration,g.iteration]
      · rw [hRun]
        apply next_iteration_natural_reset z j M yNat
        · exact y.iteration.trans (a.iteration.trans g.iteration)
        · have nBound : N≤M:=by rw [←ready.context.count];exact hNat 102
          omega
      · exact prefix_naturals_append A tape s z (tg+ta+ty) 3 (M^(2^64)) hzRun zThrough
          (newton_fixed_prefix A tape z M 3 hM yNat (by decide))
    · have y : NewtonExceptional q z := by simpa only [hSafe,ite_false] using y
      refine ⟨tg+ta+ty,?_,?_,?_,?_,?_⟩
      · nlinarith only [htg,hta,hty,Nat.zero_le m,Nat.zero_le (m*m),Nat.zero_le (m*m*m)]
      · rw [hzRun]
        intro k hk
        rw [my,a.memory k hk.1]
        exact mg k hk
      · rw [hzRun]
        exact Or.inr (exceptional_transfer s q z y
          (a.context.precision.trans ready.context.precision.symm) (a.bits.trans g.bits))
      · rw [hzRun];exact yNat
      · exact zThrough
  · refine ⟨tg,?_,?_,Or.inr bad,gNat,gThrough⟩
    · nlinarith only [htg,Nat.zero_le m,Nat.zero_le (m*m),Nat.zero_le (m*m*m)]
    · intro k hk
      exact mg k hk

#print axioms newton_step_all_paths_bounded
end SchurFormal.CheckedNewtonVM

