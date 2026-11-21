module
public import Schur.MainInitialTraceZero
public import Schur.MainFinalTraceZero
public import Schur.MainZeroTraceFit
public import Schur.MainSubdivisionAllPathsReturn
public import Schur.MainAllPathWorkPadding
public import Schur.MainRangeTraceRelation
public section
namespace SchurFormal.MainProof
open MainVM Operational ExplicitSchedule ControlGrowth AdaptiveHistory BFSLevelVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

theorem main_halted_no_request {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (base steps:ℕ) (halt:s.status=.halted base):
    mainRangeRequest (runFrom mainProgram A tape s steps)=none:=by
  have stuck:runFrom mainProgram A tape s steps=s:=by
    induction steps with
    | zero=>rfl
    | succ steps ih=>simp only [runFrom,ih,transition,halt]
  rw [stuck]
  apply main_range_request_elsewhere
  left
  rw [halt]
  intro impossible
  cases impossible

theorem main_execution_trace_of_subdivision {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (kd kp:ℕ) (hv:Valid n kd kp)
    (hcap:mainWorkCap n kd kp≤cap)
    (subdivision:∀s:MachineState mainProgram,
      MainRootConfiguration (n:=n) tape s kd kp →
      I0Memory n (requestedPrecision n kd kp) s.memory →
      (∀r,s.naturals r≤mainNativeEnvelope n kd kp) →
      ∃steps≤33+(requestParameters n kd kp).D*
          (allPathsLevelBudget (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)) n+7)+8,
        MainSubdivisionAllPathsReturn (runFrom mainProgram A tape s steps) n kd kp ∧
        traceAll (mainDescriptorFits (2*(requestParameters n kd kp).mU) cap) A tape s steps ∧
        traceSum (fun q=>rangeRequestCharge (mainRangeRequest q)) A tape s steps≤n^3-n^2):
    (∀(i:Fin cap) q,mainRangeRequest (execution mainProgram A kd kp tape i.val)=some q →
      (execution mainProgram A kd kp tape i.val).usedBits+
        (q.dimension*q.rank)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)≤cap) ∧
    (∑i:Fin cap,rangeRequestCharge (mainRangeRequest (execution mainProgram A kd kp tape i.val)))≤n^3-n^2:=by
  let initial:=SchurFormal.initialState mainProgram n kd kp
  let charge:=fun q:MachineState mainProgram=>rangeRequestCharge (mainRangeRequest q)
  let width:=(requestParameters n kd kp).mU
  have initFit:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap:=
    (main_work_cap_initial_packet n kd kp hv.1).trans hcap
  obtain ⟨TI,hTI,_,i0,outcome,native,_,initialZero⟩:=main_initial_all_paths_zero_trace tape A kd kp hv initFit
  let u:=runFrom mainProgram A tape initial TI
  have padding:=main_all_paths_total_work_padding n kd kp
  have initialBound:TI≤cap:=by omega
  have beforeFit(i:ℕ)(hi:i<TI)(q:RangeRequest)
      (request:mainRangeRequest (execution mainProgram A kd kp tape i)=some q):
      (execution mainProgram A kd kp tape i).usedBits+(q.dimension*q.rank)*(width+width)≤cap:=by
    have zero:=traceSum_zero_at charge A tape initial TI initialZero i hi
    apply main_packet_fit_of_zero_charge A kd kp tape i width q _ request
    rw [execution_eq_runFrom_initial]
    exact zero
  have sumEquality:(∑i:Fin cap,rangeRequestCharge (mainRangeRequest (execution mainProgram A kd kp tape i.val)))=
      traceSum charge A tape initial cap:=by
    rw [traceSum_eq_fin]
    apply Finset.sum_congr rfl
    intro i _
    rw [execution_eq_runFrom_initial]
  rcases outcome with stopped|ready
  · have afterZero:∀steps,traceSum charge A tape u steps=0:=by
      intro steps
      unfold traceSum
      apply Finset.sum_eq_zero
      intro i _
      change rangeRequestCharge (mainRangeRequest (runFrom mainProgram A tape u i))=0
      rw [main_halted_no_request A tape u 0 i stopped.1]
      rfl
    constructor
    · intro i q request
      by_cases before:i.val<TI
      · exact beforeFit i.val before q request
      · have state:execution mainProgram A kd kp tape i.val=runFrom mainProgram A tape u (i.val-TI):=by
          calc
            _=execution mainProgram A kd kp tape (TI+(i.val-TI)):=by rw [Nat.add_sub_of_le (by omega)]
            _=_:=by rw [execution_eq_runFrom_initial,runFrom_add]
        rw [state,main_halted_no_request A tape u 0 (i.val-TI) stopped.1] at request
        cases request
    · rw [sumEquality]
      calc
        _=traceSum charge A tape initial (TI+(cap-TI)):=congrArg (fun steps=>traceSum charge A tape initial steps) (by omega)
        _=0:=by rw [traceSum_add,initialZero,afterZero,zero_add]
        _≤n^3-n^2:=Nat.zero_le _
  · obtain ⟨TS,hTS,returned,subFits,subCharge⟩:=subdivision u ready i0 native
    let v:=runFrom mainProgram A tape u TS
    have endBound:TI+TS≤cap:=by omega
    have finalLabel:FinalLabel v.pc:=by
      rw [returned.pc]
      norm_num [FinalLabel,mainPC]
    have afterZero:=main_final_trace_zero A tape v finalLabel (cap-(TI+TS))
    have duringState(i:ℕ)(hi:TI≤ i):
        execution mainProgram A kd kp tape i=runFrom mainProgram A tape u (i-TI):=by
      calc
        _=execution mainProgram A kd kp tape (TI+(i-TI)):=by rw [Nat.add_sub_of_le hi]
        _=_:=by rw [execution_eq_runFrom_initial,runFrom_add]
    have afterState(i:ℕ)(hi:TI+TS≤ i):
        execution mainProgram A kd kp tape i=runFrom mainProgram A tape v (i-(TI+TS)):=by
      calc
        _=execution mainProgram A kd kp tape (TI+(TS+(i-(TI+TS)))):=by
          congr 1
          omega
        _=_:=by
          rw [execution_eq_runFrom_initial,runFrom_add A tape initial TI (TS+(i-(TI+TS))),
            runFrom_add A tape u TS (i-(TI+TS))]
    constructor
    · intro i q request
      by_cases before:i.val<TI
      · exact beforeFit i.val before q request
      · by_cases during:i.val<TI+TS
        · have state:=duringState i.val (by omega)
          rw [state] at request ⊢
          exact main_descriptor_fits_request _ q width cap request (subFits (i.val-TI) (by omega))
        · rw [afterState i.val (by omega),main_final_no_request A tape v finalLabel (i.val-(TI+TS))] at request
          cases request
    · rw [sumEquality]
      calc
        _=traceSum charge A tape initial (TI+(TS+(cap-(TI+TS)))):=
          congrArg (fun steps=>traceSum charge A tape initial steps) (by omega)
        _=traceSum charge A tape u TS:=by
          rw [traceSum_add charge A tape initial TI (TS+(cap-(TI+TS))),initialZero,zero_add]
          change traceSum charge A tape u (TS+(cap-(TI+TS)))=traceSum charge A tape u TS
          rw [traceSum_add charge A tape u TS (cap-(TI+TS)),afterZero,add_zero]
        _≤n^3-n^2:=subCharge

end SchurFormal.MainProof
