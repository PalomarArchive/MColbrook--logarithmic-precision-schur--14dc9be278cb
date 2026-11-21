module
public import Schur.SubdivisionAlgorithm
public import Schur.RequestGlobalGeometry
public section
namespace SchurFormal.SubdivisionValue
open ExplicitSchedule ControlGrowth
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def requestedSubdivisionControls (n kd kp b : ℕ) : Controls :=
  let p := requestParameters n kd kp
  ⟨b,p.N,p.J,p.ell,p.mU,n^3,magnitudeR p⟩

theorem requestedSubdivisionControls_budgets (n kd kp m b : ℕ)
    (hv : Valid n kd kp) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hb : requestedPrecision n kd kp ≤ b) :
    let c := requestedSubdivisionControls n kd kp b
    let p := requestParameters n kd kp
    let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
    SplitBudgets c.b n m p.K p.eta p.tau q c.magnitude p.VG p.epsilon p.zeta p.s p.d :=
  requested_split_budgets n kd kp m b hv hm hmn hb

theorem requestedSubdivisionControls_count (n kd kp b : ℕ) :
    let p := requestParameters n kd kp
    (requestedSubdivisionControls n kd kp b).newtonCount=
      scalarSignCountN (162/p.eta) (scalarSignCountJ p.K p.tau) := rfl

theorem requestedSubdivisionControls_VG (n kd kp b : ℕ) :
    let c := requestedSubdivisionControls n kd kp b
    let p := requestParameters n kd kp
    (n : ℝ)*(Nat.ceil (Real.sqrt (c.ell : ℝ)) : ℝ)=p.VG := rfl

end SchurFormal.SubdivisionValue
