module
public import Schur.RequestedFailureLedger
public import Schur.FiniteProbabilityCoupling
public section
namespace SchurFormal
open ExplicitSchedule ControlGrowth
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem uniform_event_monotone {Omega:Type*} [Fintype Omega]
    (E F:Omega→Prop) (h:∀x,E x → F x):uniformFiniteProbability E≤uniformFiniteProbability F:=by
  have subset:finiteEventSet E⊆finiteEventSet F:=by
    intro x hx
    exact (mem_finiteEventSet F x).mpr (h x ((mem_finiteEventSet E x).mp hx))
  unfold uniformFiniteProbability
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card subset) (Nat.cast_nonneg _)

theorem uniform_event_union {Omega:Type*} [Fintype Omega]
    (E F:Omega→Prop):
    uniformFiniteProbability (fun x=>E x ∨ F x)≤uniformFiniteProbability E+uniformFiniteProbability F:=by
  have union:finiteEventSet (fun x=>E x ∨ F x)=finiteEventSet E ∪ finiteEventSet F:=by
    ext x
    simp
  unfold uniformFiniteProbability
  rw [union,←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le (finiteEventSet E) (finiteEventSet F))
    (Nat.cast_nonneg _)

theorem requested_success_probability_of_failure_events {n budget:ℕ}
    (P:Program) (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (hv:Valid n kd kp)
    (delta requestedP:ℝ) (hp:0<requestedP) (encoding:RequestEncoding requestedP kp)
    (initialBad gridBad rangeBad:FairBitTape budget→Prop)
    (correct:∀tape,¬initialBad tape → ¬gridBad tape → ¬rangeBad tape →
      GoodOutput P A kd kp budget delta tape)
    (initialBound:uniformFiniteProbability initialBad≤
      5*(requestParameters n kd kp).beta+6*(n:ℝ)^2*dyadicValue (requestParameters n kd kp).ell)
    (gridBound:uniformFiniteProbability gridBad≤
      4*(n:ℝ)*(requestParameters n kd kp).eta/(requestParameters n kd kp).gridStep+
        4*(n:ℝ)/(2:ℝ)^(requestParameters n kd kp).mG)
    (rangeBound:uniformFiniteProbability rangeBad≤
      (6*dyadicValue (requestParameters n kd kp).ell+(requestParameters n kd kp).s^2)*
        ((n^3-n^2:ℕ):ℝ)):
    successProbability P A kd kp budget delta≥1-requestedP:=by
  let bad:=fun tape:FairBitTape budget=>initialBad tape ∨ gridBad tape ∨ rangeBad tape
  have contained:∀tape,¬GoodOutput P A kd kp budget delta tape → bad tape:=by
    intro tape hgood
    by_contra hbad
    apply hgood
    exact correct tape (by tauto) (by tauto) (by tauto)
  have unionBound:uniformFiniteProbability bad≤
      uniformFiniteProbability initialBad+uniformFiniteProbability gridBad+uniformFiniteProbability rangeBad:=by
    have first:=uniform_event_union initialBad (fun tape=>gridBad tape ∨ rangeBad tape)
    have second:=uniform_event_union gridBad rangeBad
    change uniformFiniteProbability (fun tape=>initialBad tape ∨ gridBad tape ∨ rangeBad tape)≤_
    linarith
  have badBound:=uniform_event_monotone (fun tape=>¬GoodOutput P A kd kp budget delta tape) bad contained
  have ledger:=requested_joint_failure_lt_request n kd kp hv requestedP hp encoding
  have complement:=uniformFiniteProbability_complement (GoodOutput P A kd kp budget delta)
  rw [successProbability_eq_finite]
  linarith

end SchurFormal
