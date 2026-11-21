module
public import Schur.CausalRangeRequests
public section
namespace SchurFormal.AdaptiveHistory
open Gaussian
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem execution_request_causal {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp steps : ℕ)
    (request : MachineState P→Option RangeRequest) :
    ∀anchor tape : FairBitTape cap,
      (∀j : Fin cap,j.val<(executionReadCount P A kd kp steps anchor).val →
        tape j=anchor j) →
      request (execution P A kd kp tape steps)=
        request (execution P A kd kp anchor steps) := by
  intro anchor tape hp
  exact congrArg request (execution_tape_prefix P A kd kp steps
    (execution P A kd kp anchor steps).usedBits anchor tape
    (fun j hj=>(hp j hj).symm) le_rfl).symm

theorem execution_range_requests_failure_probability {n cap : ℕ}
    (P : Program) (A : Matrix (Fin n) (Fin n) ℂ) (kd kp limit : ℕ)
    (request : MachineState P→Option RangeRequest)
    (theta : ℝ) (htheta : 0<theta) (b : ℕ) (hb : 2≤b)
    (ell : ℕ) (hell : 19≤ell) (zeta : ℝ) (hz : 0<zeta)
    (hz1 : zeta≤1/4) (mU : ℕ) (entryCap : ℕ)
    (hfit : ∀(tape : FairBitTape cap) (i : Fin limit) q,
      request (execution P A kd kp tape i.val)=some q →
      (execution P A kd kp tape i.val).usedBits+
        (q.dimension*q.rank)*(mU+mU)≤cap)
    (hcost : ∀tape : FairBitTape cap,
      (∑i : Fin limit,rangeRequestCharge
        (request (execution P A kd kp tape i.val)))≤entryCap)
    (hmesh : 1/((2^mU : ℕ) : ℝ)≤zeta*dyadicValue ell^2/64)
    (hprecision : roundingUnit b≤zeta*dyadicValue ell/
      ((2 : ℝ)^60*((ell : ℝ)+1)^2*((samplerSeriesCount ell zeta : ℝ)+1)^2)) :
    uniformFiniteProbability (fun tape : FairBitTape cap=>∃i : Fin limit,
      rangeRequestFailure b ell mU zeta theta
        (execution P A kd kp tape i.val).usedBits
        (request (execution P A kd kp tape i.val)) tape) ≤
      (6*dyadicValue ell+theta^2)*(entryCap : ℝ) := by
  exact causal_range_requests_failure_probability
    (fun i : Fin limit=>executionReadCount P A kd kp i.val)
    (fun i=>executionReadCount_prefixStopping P A kd kp i.val)
    (fun i tape=>request (execution P A kd kp tape i.val))
    (fun i=>execution_request_causal P A kd kp i.val request)
    theta htheta b hb ell hell zeta hz hz1 mU entryCap (fun i tape=>hfit tape i) hcost
    hmesh hprecision

end SchurFormal.AdaptiveHistory
