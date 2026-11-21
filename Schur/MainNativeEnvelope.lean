module
public import Schur.MainTableMagnitude
public import Schur.MainThresholdSteps
public import Schur.NativeLiteralBudget
public import Schur.SamplerTrigBounds
public import Schur.BFSHeapLayout
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

@[expose] noncomputable def mainEnvelopeBase (n kd kp:ℕ):ℕ:=
  2^30+parameterNaturalBound n kd kp+fixedNativeLiteralCap mainProgram+
    nativeLiteralBudget SamplerTrigVM.trigProgram+2+LocalSplitVM.splitNativeLiteralBudget
@[expose] noncomputable def mainNativeEnvelope (n kd kp:ℕ):ℕ:=(mainEnvelopeBase n kd kp)^512

theorem main_envelope_base_bounds (n kd kp:ℕ):
    2^30≤mainEnvelopeBase n kd kp ∧
      parameterNaturalBound n kd kp≤mainEnvelopeBase n kd kp ∧
      fixedNativeLiteralCap mainProgram≤mainEnvelopeBase n kd kp ∧
      nativeLiteralBudget SamplerTrigVM.trigProgram+2≤mainEnvelopeBase n kd kp:=by
  unfold mainEnvelopeBase
  omega

theorem main_envelope_power_bound (n kd kp k:ℕ) (hk:k≤512):
    mainEnvelopeBase n kd kp^k≤mainNativeEnvelope n kd kp:=by
  have hh:1≤mainEnvelopeBase n kd kp:=by have:=(main_envelope_base_bounds n kd kp).1;omega
  exact Nat.pow_le_pow_right hh hk

theorem main_envelope_base_le (n kd kp:ℕ):mainEnvelopeBase n kd kp≤mainNativeEnvelope n kd kp:=by
  simpa only [pow_one] using main_envelope_power_bound n kd kp 1 (by decide)

theorem main_envelope_split_literal_budget (n kd kp:ℕ):
    LocalSplitVM.splitNativeLiteralBudget≤mainNativeEnvelope n kd kp:=by
  have bound:LocalSplitVM.splitNativeLiteralBudget≤mainEnvelopeBase n kd kp:=by
    unfold mainEnvelopeBase
    omega
  exact bound.trans (main_envelope_base_le n kd kp)

theorem main_envelope_exponential:NatExponentialBound mainNativeEnvelope:=
  natExponential_pow (natExponential_add
    (natExponential_add
      (natExponential_add (natExponential_add
        (natExponential_add (natExponential_const (2^30)) parameterNaturalBound_exponential)
        (natExponential_const (fixedNativeLiteralCap mainProgram)))
        (natExponential_const (nativeLiteralBudget SamplerTrigVM.trigProgram)))
      (natExponential_const 2))
    (natExponential_const LocalSplitVM.splitNativeLiteralBudget)) 512

theorem main_envelope_bitLength_linear (c:ℕ):
    LinearBound (fun n kd kp=>(mainNativeEnvelope n kd kp^c).bits.length):=
  bitLength_linear_of_exponential (natExponential_pow main_envelope_exponential c)

theorem main_envelope_basic (n kd kp:ℕ) (hv:Valid n kd kp):
    2^30≤mainNativeEnvelope n kd kp ∧
      parameterNaturalBound n kd kp≤mainNativeEnvelope n kd kp ∧
      fixedNativeLiteralCap mainProgram≤mainNativeEnvelope n kd kp ∧
      nativeLiteralBudget SamplerTrigVM.trigProgram+2≤mainNativeEnvelope n kd kp ∧
      n≤mainEnvelopeBase n kd kp ∧
      ∀i:Fin 441,scheduleValue n kd kp i≤mainEnvelopeBase n kd kp:=by
  have base:=main_envelope_base_bounds n kd kp
  have endBound:=main_envelope_base_le n kd kp
  have val:∀i:Fin 441,scheduleValue n kd kp i≤mainEnvelopeBase n kd kp:=
    fun i=>(main_schedule_value_bound n kd kp hv i).trans base.2.1
  refine ⟨base.1.trans endBound,base.2.1.trans endBound,base.2.2.1.trans endBound,
    base.2.2.2.trans endBound,?_,val⟩
  simpa only [scheduleValue_order n kd kp hv] using val 0

theorem main_envelope_power_two (n kd kp:ℕ) (hv:Valid n kd kp):
    2^(gammaExponent n kd kp)≤mainNativeEnvelope n kd kp ∧
      2^((requestParameters n kd kp).H)≤mainNativeEnvelope n kd kp ∧
      6*2^((requestParameters n kd kp).mU)≤mainNativeEnvelope n kd kp ∧
      2^(thresholdExponent n kd kp)≤mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hbase:=main_envelope_base_bounds n kd kp
  have hB:2^30≤B:=hbase.1
  have hparam:parameterNaturalBound n kd kp≤B:=hbase.2.1
  have h2:2≤B:=by omega
  have hGamma:2^(gammaExponent n kd kp)≤B:=(main_gamma_power_bound n kd kp hv).trans hparam
  have hGrid:2^((requestParameters n kd kp).H)≤B:=(main_grid_power_bound n kd kp hv).trans hparam
  have hWord:6*2^((requestParameters n kd kp).mU)≤B^2:=by
    have hw:=main_word_power_bound n kd kp hv
    have hh:12*B≤B*B:=Nat.mul_le_mul_right B (by omega)
    rw [pow_two]
    nlinarith
  have hMag:2^(scheduleValue n kd kp 440)≤B^2:=by
    have hm:=main_magnitude_power_bound n kd kp hv
    have hh:2*B≤B*B:=Nat.mul_le_mul_right B h2
    rw [pow_two]
    nlinarith
  have hThreshold:2^(thresholdExponent n kd kp)≤B^200:=by
    calc
      2^(thresholdExponent n kd kp)≤2^(100*scheduleValue n kd kp 440):=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _=(2^(scheduleValue n kd kp 440))^100:=by rw [←pow_mul];congr 1;omega
      _≤(B^2)^100:=Nat.pow_le_pow_left hMag 100
      _=B^200:=by rw [←pow_mul]
  exact ⟨hGamma.trans (main_envelope_base_le n kd kp),hGrid.trans (main_envelope_base_le n kd kp),
    hWord.trans (main_envelope_power_bound n kd kp 2 (by decide)),
    hThreshold.trans (main_envelope_power_bound n kd kp 200 (by decide))⟩

end SchurFormal.MainVM
