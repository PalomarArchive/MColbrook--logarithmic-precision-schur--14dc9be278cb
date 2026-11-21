module
public import Schur.GaussianCappedRange
public import Schur.AdaptiveWeightedHistory
public section
namespace SchurFormal.AdaptiveHistory
open Gaussian
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

structure RangeRequest where
  dimension : ℕ
  rank : ℕ
  projector : EuclideanSpace ℂ (Fin dimension) →L[ℂ]
    EuclideanSpace ℂ (Fin dimension)

@[expose] def rangeRequestCharge : Option RangeRequest → ℕ
  | none => 0
  | some request => request.dimension*request.rank

@[expose] noncomputable def rangeRequestFailure {cap : ℕ}
    (b ell mU : ℕ) (zeta theta : ℝ) (start : ℕ)
    (request : Option RangeRequest) (tape : FairBitTape cap) : Prop :=
  match request with
  | none => False
  | some q => RangeHistoryAdmissible q.projector q.rank ∧
      ¬RangeSampleWitness q.dimension q.rank b (samplerSeriesCount ell zeta)
        ell mU q.projector zeta theta
        (RandomWordVM.segmentTape tape start
          ((q.dimension*q.rank)*(mU+mU)))

theorem causal_range_request_failure_count {cap : ℕ}
    (stop : FairBitTape cap→Fin (cap+1)) (hstopping : PrefixStopping stop)
    (request : FairBitTape cap→Option RangeRequest)
    (hcausal : ∀ anchor tape,
      (∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j) →
        request tape=request anchor)
    (theta : ℝ) (htheta : 0<theta) (b : ℕ) (hb : 2≤b)
    (ell : ℕ) (hell : 19≤ell) (zeta : ℝ) (hz : 0<zeta)
    (hz1 : zeta≤1/4) (mU : ℕ)
    (hfit : ∀ tape q,request tape=some q →
      (stop tape).val+(q.dimension*q.rank)*(mU+mU)≤cap)
    (hmesh : 1/((2^mU : ℕ) : ℝ)≤zeta*dyadicValue ell^2/64)
    (hprecision : roundingUnit b≤zeta*dyadicValue ell/
      ((2 : ℝ)^60*((ell : ℝ)+1)^2*((samplerSeriesCount ell zeta : ℝ)+1)^2))
    (anchor : FairBitTape cap) :
    (∑tape : FairBitTape cap,
      if ∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j then
        (if rangeRequestFailure b ell mU zeta theta (stop tape).val
          (request tape) tape then (1 : ℝ) else 0) else 0) ≤
      (((rangeRequestCharge (request anchor) : ℕ) : ℝ)*
        (6*dyadicValue ell+theta^2))*
      (∑tape : FairBitTape cap,
        if ∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j then
          (1 : ℝ) else 0) := by
  classical
  cases hr : request anchor with
  | none =>
    have hzero : (∑tape : FairBitTape cap,
      if ∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j then
        (if rangeRequestFailure b ell mU zeta theta (stop tape).val
          (request tape) tape then (1 : ℝ) else 0) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro tape _
      by_cases hp : ∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j
      · simp [hp,hcausal anchor tape hp,hr,rangeRequestFailure]
      · simp [hp]
    simp only [hzero,hr,rangeRequestCharge,Nat.cast_zero,zero_mul,le_refl]
  | some q =>
    have hcount:=capped_range_failure_count (stop anchor).val q.dimension q.rank
      q.projector anchor theta htheta b hb ell hell zeta hz hz1 mU
      (hfit anchor q hr) hmesh hprecision
    rw [←indicator_sum_eq_card,←indicator_sum_eq_card] at hcount
    have heq :
      (∑tape : FairBitTape cap,
        if ∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j then
          (if rangeRequestFailure b ell mU zeta theta (stop tape).val
            (request tape) tape then (1 : ℝ) else 0) else 0)=
      (∑tape : FairBitTape cap,
        if (∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j) ∧
          RangeHistoryAdmissible q.projector q.rank ∧
            ¬RangeSampleWitness q.dimension q.rank b (samplerSeriesCount ell zeta)
              ell mU q.projector zeta theta
              (RandomWordVM.segmentTape tape (stop anchor).val
                ((q.dimension*q.rank)*(mU+mU))) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro tape _
      by_cases hp : ∀j : Fin cap,j.val<(stop anchor).val→tape j=anchor j
      · simp only [hcausal anchor tape hp,hr,hstopping anchor tape hp,rangeRequestFailure]
        split_ifs <;> simp_all
      · simp [hp]
    rw [heq]
    simpa only [hr,rangeRequestCharge] using hcount

theorem causal_range_requests_failure_probability {cap : ℕ}
    {I : Type*} [Fintype I]
    (stop : I→FairBitTape cap→Fin (cap+1))
    (hstopping : ∀i,PrefixStopping (stop i))
    (request : I→FairBitTape cap→Option RangeRequest)
    (hcausal : ∀i anchor tape,
      (∀j : Fin cap,j.val<(stop i anchor).val→tape j=anchor j) →
        request i tape=request i anchor)
    (theta : ℝ) (htheta : 0<theta) (b : ℕ) (hb : 2≤b)
    (ell : ℕ) (hell : 19≤ell) (zeta : ℝ) (hz : 0<zeta)
    (hz1 : zeta≤1/4) (mU : ℕ) (entryCap : ℕ)
    (hfit : ∀i tape q,request i tape=some q →
      (stop i tape).val+(q.dimension*q.rank)*(mU+mU)≤cap)
    (hcost : ∀tape,(∑i : I,rangeRequestCharge (request i tape))≤entryCap)
    (hmesh : 1/((2^mU : ℕ) : ℝ)≤zeta*dyadicValue ell^2/64)
    (hprecision : roundingUnit b≤zeta*dyadicValue ell/
      ((2 : ℝ)^60*((ell : ℝ)+1)^2*((samplerSeriesCount ell zeta : ℝ)+1)^2)) :
    uniformFiniteProbability (fun tape=>∃i : I,
      rangeRequestFailure b ell mU zeta theta (stop i tape).val
        (request i tape) tape) ≤
      (6*dyadicValue ell+theta^2)*(entryCap : ℝ) := by
  classical
  have hpast (i : I) (tape : FairBitTape cap) :
      request i (observedHistory (stop i) tape).2=request i tape := by
    apply hcausal i tape
    intro j hj
    simp [observedHistory,hj]
  apply adaptive_prefix_cost_union_failure_probability stop hstopping
    (fun i tape=>rangeRequestFailure b ell mU zeta theta (stop i tape).val
      (request i tape) tape)
    (fun i history=>(rangeRequestCharge (request i history.2) : ℝ))
    (6*dyadicValue ell+theta^2) (entryCap : ℝ)
  · unfold dyadicValue
    positivity
  · intro tape
    simp only [hpast]
    exact_mod_cast hcost tape
  · intro i anchor
    simpa only [hpast,mul_comm] using
      causal_range_request_failure_count (stop i) (hstopping i) (request i)
        (hcausal i) theta htheta b hb ell hell zeta hz hz1 mU
        (hfit i) hmesh hprecision anchor

end SchurFormal.AdaptiveHistory
