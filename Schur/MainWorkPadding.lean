module
public import Schur.MainCostEnvelope
public import Schur.MainInitialRun
public section
namespace SchurFormal.MainVM
open ExplicitSchedule ControlGrowth NativeSchedule.Circuit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

theorem main_work_cap_tape_room (n kd kp:ℕ):
    2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤mainWorkCap n kd kp:=by
  let p:=requestParameters n kd kp
  have small:2*p.mU+2*p.mG≤mainScalarCost n kd kp:=by
    dsimp only [mainScalarCost,p]
    omega
  have square:n^3≤(n+1)^3:=Nat.pow_le_pow_left (Nat.le_succ n) 3
  have one:1≤(n+1)^3:=Nat.one_le_pow _ _ (by omega)
  calc
    2*p.mU*n^3+2*p.mG≤2*p.mU*(n+1)^3+2*p.mG*(n+1)^3:=
      Nat.add_le_add (Nat.mul_le_mul_left _ square)
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*p.mG) one)
    _=(n+1)^3*(2*p.mU+2*p.mG):=by ring
    _≤(n+1)^3*mainScalarCost n kd kp:=Nat.mul_le_mul_left _ small
    _≤mainWorkCap n kd kp:=Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem main_work_cap_initial_packet (n kd kp:ℕ) (hn:0<n):
    mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤mainWorkCap n kd kp:=by
  have order:n*n≤n^3:=by simpa only [pow_two] using Nat.pow_le_pow_right hn (by decide:2≤3)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ order) _).trans (main_work_cap_tape_room n kd kp)

theorem main_outer_work_padding (n kd kp:ℕ):
    mainInitialisationCost n kd kp+33+(48*n^2+50)≤(n+1)^3*mainScalarCost n kd kp:=by
  let p:=requestParameters n kd kp
  let base:=parameterPlan.cost (initialTable n kd kp)+3*gammaExponent n kd kp+
    3*p.H+3*thresholdExponent n kd kp+33*p.J+10*p.mG+791
  let sample:=1024*(p.mU+p.J+1)
  have h1:1≤(n+1)^3:=Nat.one_le_pow _ _ (by omega)
  have h2:(n+1)^2≤(n+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have hn:n≤(n+1)^3:=(Nat.le_succ n).trans (Nat.le_self_pow (by decide) _)
  have hn2:n^2≤(n+1)^3:=(Nat.pow_le_pow_left (Nat.le_succ n) 2).trans h2
  have hbase:base≤(n+1)^3*base:=by simpa only [Nat.one_mul] using Nat.mul_le_mul_right base h1
  have hsample:(n+1)^2*sample≤(n+1)^3*sample:=Nat.mul_le_mul_right sample h2
  have lhs:mainInitialisationCost n kd kp+33+(48*n^2+50)=base+64*n^2+10*n+(n+1)^2*sample:=by
    dsimp only [mainInitialisationCost,mainFormationPreparationCost,base,sample,p]
    ring
  rw [lhs]
  calc
    _≤(n+1)^3*base+64*(n+1)^3+10*(n+1)^3+(n+1)^3*sample:=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbase (Nat.mul_le_mul_left 64 hn2))
        (Nat.mul_le_mul_left 10 hn)) hsample
    _=(n+1)^3*(base+sample+74):=by ring
    _≤(n+1)^3*mainScalarCost n kd kp:=by
      apply Nat.mul_le_mul_left
      dsimp only [mainScalarCost,base,sample,p]
      omega

end SchurFormal.MainVM
