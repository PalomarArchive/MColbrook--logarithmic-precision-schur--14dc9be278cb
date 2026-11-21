module
public import Schur.MainSourceEventCorrectness
public import Schur.MainSourceRepeatCallLayout
public import Schur.MainFinalOutputValue
public section
namespace SchurFormal.MainProof
open MainVM Operational SubdivisionValue ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

/-- Outside the three literal failure events, the compiled finite program
has the same successful output as the proved value algorithm. The eventual
halt premise concerns the independently established every-path resource bound. -/
theorem main_good_output_of_failure_events {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (hv : Valid n kd kp)
    (hA : spectralNorm A ≤ 1) (tape : FairBitTape cap)
    (haltSteps haltBase : ℕ)
    (halt : (execution mainProgram A kd kp tape haltSteps).status=.halted haltBase)
    (haltLimit : haltSteps ≤ cap)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG ≤ cap)
    (initialGood : ¬mainInitialBad A kd kp tape) (gridGood : ¬mainGridBad A kd kp tape)
    (rangeGood : ¬mainRangeBad A kd kp cap tape) :
    GoodOutput mainProgram A kd kp cap (dyadicValue kd) tape := by
  let p := requestParameters n kd kp
  let b := requestedPrecision n kd kp
  let bits := RandomWordVM.segmentTape tape 0 ((n*n)*(p.mU+p.mU))
  let Ghat := initialSampleMatrix n b p.J p.ell p.mU bits
  have initFit : mainInitialBits n kd kp+2*p.mG ≤ cap := by
    have powers : n*n ≤ n^3 := by
      simpa only [pow_two] using Nat.pow_le_pow_right hv.1 (show 2 ≤ 3 by decide)
    have count : mainInitialBits n kd kp=2*p.mU*(n*n) := rfl
    rw [count]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (2*p.mU) powers) _).trans room
  obtain ⟨final,success,tri,residual,orthogonal⟩ :=
    main_source_correct_of_failure_events A kd kp hv hA tape cap haltSteps haltBase
      halt haltLimit room initialGood gridGood rangeGood
  obtain ⟨cert,_,T₀,_,ready,_,_,_⟩ :=
    main_good_initial_entry A kd kp hv hA tape initFit initialGood
  let s₀ := runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) T₀
  have actualReady : MainReadyToSubdivide tape A Ghat s₀ kd kp := ready
  have sourceSuccess : runSubdivision tape (requestedSubdivisionControls n kd kp b)
      p.D (formationInput b p.gamma A Ghat)
      (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
      (mainInitialBits n kd kp+2*p.mG) (n*n)=some final := success
  obtain ⟨T₁,_,ctx,pc,flag,_,storedS,storedQ,nc,_,_,roomS,roomQ⟩ :=
    main_subdivision_some_layout tape A Ghat s₀ kd kp hv actualReady room final sourceSuccess
  let s₁ := runFrom mainProgram A tape s₀ T₁
  have outputBase : s₁.naturals (heapBaseRegister 16)=BFSHeap.base n .output := by
    have frame : s₁.naturals (heapBaseRegister 16)=s₀.naturals (heapBaseRegister 16) := nc 528
    exact frame.trans (actualReady.heap 16)
  have output := main_final_normal_value A tape s₁ kd kp
    (s₁.naturals (mainN 54)) (s₁.naturals (mainN 9)) hv pc ctx flag
    rfl rfl outputBase roomQ roomS
  let candidate := T₀+(T₁+(48*n^2+46))
  have candidateExecution : execution mainProgram A kd kp tape candidate=
      runFrom mainProgram A tape s₁ (48*n^2+46) := by
    rw [execution_eq_runFrom_initial,Operational.runFrom_add,Operational.runFrom_add]
  have candidateHalt : (execution mainProgram A kd kp tape candidate).status=
      .halted (BFSHeap.base n .output) := by
    rw [candidateExecution]
    exact output.1
  have pair : representedOutput (n:=n) (execution mainProgram A kd kp tape candidate)=
      (final.Q,final.S) := by
    rw [candidateExecution,output.2.2.2,storedQ,storedS]
  exact good_output_of_eventual_halted_pair mainProgram A final.Q final.S kd kp tape
    haltSteps haltBase candidate (BFSHeap.base n .output) (dyadicValue kd) haltLimit
    halt candidateHalt pair (le_of_lt residual) (le_of_lt orthogonal)

end SchurFormal.MainProof
