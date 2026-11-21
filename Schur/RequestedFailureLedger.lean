module
public import Schur.RequestSplitBudgets
public import Schur.DetectorBudget
public section
namespace SchurFormal.ExplicitSchedule
open ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem requested_grid_failure_budget (n kd kp : ℕ) (hv : Valid n kd kp) :
    let p := requestParameters n kd kp
    4*(n : ℝ)*p.eta/p.gridStep+4*(n : ℝ)/(2 : ℝ)^p.mG ≤ p.beta := by
  let p := requestParameters n kd kp
  have hn : (0 : ℝ)<n:=Nat.cast_pos.mpr hv.1
  have hbeta:=beta_positive n kd kp
  have hh : 0<p.gridStep := by
    change 0<8*dyadicValue p.H
    unfold dyadicValue
    positivity
  exact gridBudget_le (n : ℝ) p.gridStep p.eta ((2 : ℝ)^p.mG) p.beta
    hn hh (by positivity) hbeta rfl
    (log2Ceil_power_bound (8*(n : ℝ)/p.beta) (by positivity))

theorem requested_range_only_entries (n : ℕ) (hn : 0<n) :
    n^2+(n^3-n^2)=n^3 := by
  have h:n^2≤n^3:=Nat.pow_le_pow_right hn (by decide : 2≤3)
  omega

theorem requested_joint_failure_ledger (n kd kp : ℕ) (hv : Valid n kd kp) :
    let p := requestParameters n kd kp
    5*p.beta+6*(n : ℝ)^2*dyadicValue p.ell+
      (4*(n : ℝ)*p.eta/p.gridStep+4*(n : ℝ)/(2 : ℝ)^p.mG)+
      (6*dyadicValue p.ell+p.s^2)*((n^3-n^2 : ℕ) : ℝ) ≤
        31*dyadicValue kp/32 := by
  let p := requestParameters n kd kp
  let C:=n^3-n^2
  have hn : (0 : ℝ)<n:=Nat.cast_pos.mpr hv.1
  have hbeta:=beta_positive n kd kp
  have ha0 : 0≤dyadicValue p.ell := by unfold dyadicValue; positivity
  have hEntries : (n : ℝ)^2+(C : ℝ)=(n : ℝ)^3 := by
    exact_mod_cast requested_range_only_entries n hv.1
  have hC : (C : ℝ)≤(n : ℝ)^3 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hEndpoint : 6*(n : ℝ)^3*dyadicValue p.ell≤3*p.beta/4 :=
    samplerBudget_le_three_quarters (n : ℝ) p.beta _ hn
      (confidenceEndpoint_le n hv.1 p.beta hbeta)
  have hRange : (n : ℝ)^3*p.s^2≤p.beta :=
    rangeBudget_le (n : ℝ) p.beta p.s hn
      (confidenceRange_sufficient n hv.1 p.beta hbeta)
  have hGrid:=requested_grid_failure_budget n kd kp hv
  have hRangeOnly : (C : ℝ)*p.s^2≤p.beta :=
    (mul_le_mul_of_nonneg_right hC (sq_nonneg p.s)).trans hRange
  have hEq : 6*(n : ℝ)^2*dyadicValue p.ell+
      (6*dyadicValue p.ell+p.s^2)*(C : ℝ)=
      6*(n : ℝ)^3*dyadicValue p.ell+(C : ℝ)*p.s^2 := by
    nlinarith [congrArg (fun x : ℝ=>6*x*dyadicValue p.ell) hEntries]
  change 5*p.beta+6*(n : ℝ)^2*dyadicValue p.ell+
      (4*(n : ℝ)*p.eta/p.gridStep+4*(n : ℝ)/(2 : ℝ)^p.mG)+
      (6*dyadicValue p.ell+p.s^2)*(C : ℝ) ≤ _
  have hBeta : p.beta=dyadicValue kp/8 := rfl
  nlinarith

theorem requested_joint_failure_lt_request (n kd kp : ℕ) (hv : Valid n kd kp)
    (requestedP : ℝ) (hp : 0<requestedP) (hencoding : RequestEncoding requestedP kp) :
    let p := requestParameters n kd kp
    5*p.beta+6*(n : ℝ)^2*dyadicValue p.ell+
      (4*(n : ℝ)*p.eta/p.gridStep+4*(n : ℝ)/(2 : ℝ)^p.mG)+
      (6*dyadicValue p.ell+p.s^2)*((n^3-n^2 : ℕ) : ℝ)<requestedP := by
  have h:=requested_joint_failure_ledger n kd kp hv
  have hdelta : 0<dyadicValue kp := by unfold dyadicValue; positivity
  exact h.trans_lt ((detector_ledger_lt (dyadicValue kp) hdelta).trans_le hencoding.2)

end SchurFormal.ExplicitSchedule
