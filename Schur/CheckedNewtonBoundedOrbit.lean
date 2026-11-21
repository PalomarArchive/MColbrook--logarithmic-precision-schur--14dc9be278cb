module
public import Schur.CheckedNewtonAllPathOrbit
public import Schur.CheckedNewtonBoundedStep
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem newton_remaining_all_paths_bounded {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b ybase rbase ubase xbase scratch N : ℕ) (R : ℝ)
    (j k : ℕ) (hb : 2≤b) (hm : 1≤m) (hjk : j+k=N)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hux : ubase+2*m*m≤xbase)
    (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (ready : NewtonReady s b m ybase rbase ubase xbase scratch N R j)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hYcap : ybase+2*m*m+1≤M) (hRcap : rbase+2*m*m+1≤M)
    (hUcap : ubase+2*m*m+1≤M) (hXcap : xbase+2*m*m+1≤M)
    (hroom : QRApplyVM.applyWorkspaceEnd m (QRFactorVM.factorApplyWork m scratch)+1≤M) :
    ∃steps,steps≤k*(32768*(m+1)^3)+1 ∧
      NewtonFinished s (runFrom newtonProgram A tape s steps) ∧
      (∀a,NewtonMemoryOutside m ybase rbase ubase xbase scratch a→(runFrom newtonProgram A tape s steps).memory a=s.memory a) ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M^(2^64)) := by
  induction k generalizing s j with
  | zero =>
    have hj : j=N := by omega
    have he := loop_complete A tape s b m ybase rbase ubase xbase scratch N R j ready (by omega)
    refine ⟨1,by simp,?_,?_,?_,newton_fixed_prefix A tape s M 1 hM hNat (by decide)⟩
    · rw [he]
      refine ⟨rfl,ready.context.status,rfl,rfl,?_,?_⟩
      · change s.naturals 108≤1
        rw [ready.context.flag]
        omega
      · rw [←he]
        exact runFrom_storageInvariant _ A tape s ready.storage _
    · rw [he]
      intro a ha; rfl
    · rw [he];exact hNat
  | succ k ih =>
    obtain ⟨ts,hts,ms,outcome,stepNat,stepThrough⟩ := newton_step_all_paths_bounded A tape s b ybase rbase ubase xbase scratch N R j
      hb hm (by omega) hyr hru hus hux hsmall ready M hM hNat hYcap hRcap hUcap hXcap hroom
    let p := runFrom newtonProgram A tape s ts
    rcases outcome with ⟨next,bits⟩|bad
    · obtain ⟨tr,htr,rest,mr,restNat,restThrough⟩ := ih p (j+1) (by omega) next stepNat
      have hRun : runFrom newtonProgram A tape s (ts+tr)=runFrom newtonProgram A tape p tr := by
        rw [Operational.runFrom_add]
      refine ⟨ts+tr,?_,?_,?_,?_,?_⟩
      · calc
          ts+tr≤32768*(m+1)^3+(k*(32768*(m+1)^3)+1) := Nat.add_le_add hts htr
          _=(k+1)*(32768*(m+1)^3)+1 := by ring
      · rw [hRun]
        exact ⟨rest.pc,rest.status,rest.precision.trans (next.context.precision.trans
          ready.context.precision.symm),rest.bits.trans bits,rest.flag,rest.storage⟩
      · rw [hRun]
        intro a ha
        exact (mr a ha).trans (ms a ha)
      · rw [hRun];exact restNat
      · exact prefix_naturals_append A tape s p ts tr (M^(2^64)) rfl stepThrough restThrough
    · refine ⟨ts,?_,⟨bad.pc,bad.status,bad.precision,bad.bits,bad.flag.le,bad.storage⟩,ms,stepNat,stepThrough⟩
      calc
        ts≤32768*(m+1)^3 := hts
        _≤(k+1)*(32768*(m+1)^3)+1 := by nlinarith only [Nat.zero_le (k*(32768*(m+1)^3))]

#print axioms newton_remaining_all_paths_bounded
end SchurFormal.CheckedNewtonVM
