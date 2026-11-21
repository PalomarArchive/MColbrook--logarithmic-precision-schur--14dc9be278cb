module
public import Schur.Rounding
public import Schur.RequestEncoding
public import Schur.RequestGrowthTransfer
public import Schur.MainSuccessBudget
public section
namespace SchurFormal
open ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem runWithinBounds_mono_word {n cap:ℕ} (P:Program)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap)
    (small large:ℝ) (hword:small≤large)
    (h:RunWithinBounds P A kd kp cap small tape):
    RunWithinBounds P A kd kp cap large tape:=by
  obtain ⟨halt,⟨b,hb,hp,hbword⟩,cost,controls,tri⟩:=h
  refine ⟨halt,⟨b,hb,hp,hbword.trans hword⟩,cost,?_,tri⟩
  intro t ht
  exact ⟨fun i=>((controls t ht).1 i).trans hword,(controls t ht).2⟩

theorem successProbability_mono_delta {n cap:ℕ} (P:Program)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (small large:ℝ) (h:small≤large):
    successProbability P A kd kp cap small≤successProbability P A kd kp cap large:=by
  rw [successProbability_eq_finite,successProbability_eq_finite]
  apply uniform_event_monotone
  intro tape ht
  exact ⟨ht.1.trans h,ht.2.trans h⟩

/-- These obligations concern a fixed finite program on every tape length above
its proved work cap. They must be discharged before this assembly lemma applies. -/
structure EncodedMainGuarantees (P:Program) (work words:ℕ→ℕ→ℕ→ℕ):Prop where
  run : ∀n kd kp cap,Valid n kd kp → work n kd kp≤cap →
    ∀A:Matrix (Fin n) (Fin n) ℂ,spectralNorm A≤1 → ∀tape:FairBitTape cap,
      RunWithinBounds P A kd kp cap (words n kd kp:ℝ) tape
  probability : ∀n kd kp cap,Valid n kd kp → work n kd kp≤cap →
    ∀A:Matrix (Fin n) (Fin n) ℂ,spectralNorm A≤1 →
      successProbability P A kd kp cap (dyadicValue kd)≥1-dyadicValue kp

theorem encoded_main_guarantees_imply_main (P:Program) (work words:ℕ→ℕ→ℕ→ℕ)
    (cert:EncodedMainGuarantees P work words)
    (wordGrowth:LinearBound words)
    (workGrowth:∃a:ℝ,0<a ∧ ∀n kd kp,Valid n kd kp →
      (work n kd kp:ℝ)≤a*(n:ℝ)^3*(inputScale n kd kp:ℝ)^2):MainTheorem:=by
  obtain ⟨a,ha,hw⟩:=workGrowth
  obtain ⟨b,hb,hwords⟩:=linear_to_requested_log wordGrowth
  let d:=a*(3/Real.log 2)^2
  have hd:0<d:=by dsimp only [d];positivity
  let C:=d+b
  have hC:0<C:=by dsimp only [C];linarith
  refine ⟨primitiveRoundingCorrect,requestCoverage,P,C,hC,?_⟩
  intro n hn delta p hdelta hdeltaHalf hp hpHalf kd kp hkd hkp A hA
  have hv:=requestEncoding_valid n kd kp hn delta p hdeltaHalf hpHalf hkd hkp
  have hL:0<logarithmicScale n delta p:=
    lt_trans (by positivity) (logarithmicScale_lower n hn delta p hdelta hdeltaHalf hp hpHalf)
  have hscale:=inputScale_le_requested_log n kd kp hn delta p hdelta hdeltaHalf hp hpHalf hkd hkp
  have hS:0≤(inputScale n kd kp:ℝ):=Nat.cast_nonneg _
  have workBound:(work n kd kp:ℝ)≤C*(n:ℝ)^3*logarithmicScale n delta p^2:=by
    calc
      _≤a*(n:ℝ)^3*(inputScale n kd kp:ℝ)^2:=hw n kd kp hv
      _≤a*(n:ℝ)^3*((3/Real.log 2)*logarithmicScale n delta p)^2:=by gcongr
      _=d*(n:ℝ)^3*logarithmicScale n delta p^2:=by dsimp only [d];ring
      _≤C*(n:ℝ)^3*logarithmicScale n delta p^2:=by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [C]
        linarith
  have capFits:work n kd kp≤operationCap C n delta p:=Nat.le_floor workBound
  have wordBound:(words n kd kp:ℝ)≤C*logarithmicScale n delta p:=by
    have hh:=hwords n kd kp hn delta p hdelta hdeltaHalf hp hpHalf hkd hkp
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) hL.le)
  refine ⟨?_,?_⟩
  · intro tape
    exact runWithinBounds_mono_word P A kd kp tape _ _ wordBound
      (cert.run n kd kp _ hv capFits A hA tape)
  · have pbound:=cert.probability n kd kp _ hv capFits A hA
    have mono:=successProbability_mono_delta (cap:=operationCap C n delta p) P A kd kp
      (dyadicValue kd) delta hkd.2
    linarith [hkp.2]

end SchurFormal
