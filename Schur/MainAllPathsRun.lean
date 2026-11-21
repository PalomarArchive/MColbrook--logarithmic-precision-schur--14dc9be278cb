module
public import Schur.MainRunFromSubdivision
public import Schur.MainSubdivisionAllPathsCall
public section
namespace SchurFormal.MainVM
open Operational ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

theorem main_all_paths_halt {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (kd kp:ℕ) (hv:Valid n kd kp)
    (hcap:mainWorkCap n kd kp≤cap):
    ∃steps≤mainWorkCap n kd kp,∃base,
      (execution mainProgram A kd kp tape steps).status=.halted base ∧
      (execution mainProgram A kd kp tape steps).precision=some (requestedPrecision n kd kp) ∧
      UpperTriangular (representedOutput (n:=n) (execution mainProgram A kd kp tape steps)).2 ∧
      ∀t,t≤steps → ∀r,(execution mainProgram A kd kp tape t).naturals r≤mainNativeEnvelope n kd kp^(2^256):=by
  apply main_all_paths_halt_of_subdivision A tape kd kp hv hcap
  intro s ready exceptional native
  have room:2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤cap:=
    (main_work_cap_tape_room n kd kp).trans hcap
  obtain ⟨steps,bound,returned,_,last,through⟩:=main_subdivision_all_paths tape A s kd kp hv
    ready exceptional native room
  refine ⟨steps,bound,returned,last,?_⟩
  intro t ht r
  exact (through t ht r).trans (Nat.pow_le_pow_right
    (by have four:=(main_envelope_basic n kd kp hv).1;omega) (by decide))

theorem main_run_within_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (kd kp:ℕ) (hv:Valid n kd kp)
    (hcap:mainWorkCap n kd kp≤cap):
    RunWithinBounds mainProgram A kd kp cap (mainWordCap n kd kp:ℝ) tape:=by
  obtain ⟨steps,bound,base,halt,precision,triangle,native⟩:=main_all_paths_halt A tape kd kp hv hcap
  apply runWithinBounds_of_halted mainProgram A kd kp tape steps base (requestedPrecision n kd kp)
    (mainWordCap n kd kp) (bound.trans hcap) halt precision (requestedPrecision_ge_two n kd kp)
    (le_max_left _ _) _ triangle
  intro t ht r
  exact main_native_bit_length_bound n kd kp _ (native t ht r)

end SchurFormal.MainVM
