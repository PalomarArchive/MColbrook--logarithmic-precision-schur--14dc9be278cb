module
public import Schur.MainSweepHeapResources
public import Schur.MainSweepLiteralBounds
public import Schur.MainSamplerResources
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM SubdivisionValue NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem main_envelope_reservation (n kd kp:ℕ) (hv:Valid n kd kp):
    n^3+n*n≤mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hB:2≤B:=by have h:=(main_envelope_base_bounds n kd kp).1;omega
  have hn:n≤B:=(main_envelope_basic n kd kp hv).2.2.2.2.1
  have square:B^2≤B^3:=Nat.pow_le_pow_right (by omega) (by decide)
  calc
    n^3+n*n≤B^3+B^2:=by
      simpa only [pow_two] using Nat.add_le_add (Nat.pow_le_pow_left hn 3) (Nat.pow_le_pow_left hn 2)
    _≤B^3+B^3:=Nat.add_le_add_left square _
    _=B^3*2:=by omega
    _≤B^3*B:=Nat.mul_le_mul_left _ hB
    _=B^4:=by ring
    _≤mainNativeEnvelope n kd kp:=main_envelope_power_bound n kd kp 4 (by decide)

theorem main_sweep_natural_resources (n kd kp:ℕ) (R:ℝ) (ss qs:Bool) (hv:Valid n kd kp):
    SweepNaturalResources (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (mainSweepData n R ss qs) (mainNativeEnvelope n kd kp):=by
  have room:=sweep_heap_extra_resources n (mainNativeEnvelope n kd kp) R ss qs
    (main_envelope_heap_capacity n kd kp hv)
  exact ⟨main_sweep_suffix_resources n kd kp R ss qs hv,room.1,room.2.1,room.2.2.1,
    room.2.2.2.1,room.2.2.2.2,main_envelope_reservation n kd kp hv,
    main_envelope_split_literal_budget n kd kp,(main_envelope_power_two n kd kp hv).2.2.1,
    main_envelope_series_budget n kd kp hv⟩

end SchurFormal.MainVM
