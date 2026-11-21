module
public import Schur.MainReadyLevelTrace
public import Schur.MainSubdivisionTraceCall
public section
namespace SchurFormal.MainVM
open MainProof Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical NativeControl.Compiler ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_subdivision_all_paths_traced {n cap : ℕ} (tape : FairBitTape cap)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (config : MainRootConfiguration (n:=n) tape s kd kp)
    (i0 : I0Memory n (requestedPrecision n kd kp) s.memory)
    (native : ∀r,s.naturals r≤mainNativeEnvelope n kd kp)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤cap) :
    ∃T≤33+(requestParameters n kd kp).D*
        (allPathsLevelBudget (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)) n+7)+8,
      let out:=runFrom mainProgram A tape s T
      MainSubdivisionAllPathsReturn out n kd kp ∧ StorageInvariant out ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      (∀t,t≤T → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^128)) ∧
      traceAll (mainDescriptorFits (2*(requestParameters n kd kp).mU) cap) A tape s T ∧
      traceSum (fun q=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest q)) A tape s T≤n^3-n*n := by
  let b:=requestedPrecision n kd kp
  let p:=requestedSubdivisionControls n kd kp b
  let M:=mainNativeEnvelope n kd kp
  have literalMain:NativeLiteralBound mainProgram M:=
    fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1
  have literal:NativeLiteralBound actualSubdivisionProgram M:=(main_subdivision_literal_bounds M literalMain).1
  have resources:∀j,SweepNaturalResources p (mainRepeatData n p.magnitude j) M:=by
    intro j
    exact main_sweep_natural_resources n kd kp p.magnitude (levelHorizontal j) (levelHorizontal j) hv
  have snapshot:∀j,(mainRepeatData n p.magnitude j).snapshot+2*(n+1)≤M:=by
    intro j
    have space:=sweep_heap_region_room n M (main_envelope_heap_capacity n kd kp hv) .snapshot
    change BFSHeap.base n .snapshot+2*(n+1)≤M
    nlinarith only [space]
  exact main_subdivision_all_paths_trace tape A s kd kp hv config i0 native room
    (main_ready_level_trace A tape p n (requestParameters n kd kp).D (2*(requestParameters n kd kp).mG) M
      (main_requested_sweep_numerics n kd kp b hv le_rfl) resources snapshot room literal)

end SchurFormal.MainVM
