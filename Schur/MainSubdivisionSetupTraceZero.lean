module
public import Schur.MainSubdivisionSetup
public import Schur.MainTraceLocations
public section
namespace SchurFormal.MainProof
open MainVM Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem subdivision_setup_step_controls {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (b : ℕ) (i : Fin 32)
    (hpc : s.pc=mainPC ⟨720+i.val,by have:=i.isLt;omega⟩)
    (hs : s.status=.running) (hp : s.precision=some b) :
    (transition mainProgram A tape s).pc=mainPC ⟨721+i.val,by have:=i.isLt;omega⟩ ∧
      (transition mainProgram A tape s).status=.running ∧
      (transition mainProgram A tape s).precision=some b := by
  fin_cases i
  all_goals simp [transition,hpc,hs,hp,main_code_720,main_code_721,main_code_722,main_code_723,main_code_724,main_code_725,main_code_726,main_code_727,main_code_728,main_code_729,main_code_730,main_code_731,main_code_732,main_code_733,main_code_734,main_code_735,main_code_736,main_code_737,main_code_738,main_code_739,main_code_740,main_code_741,main_code_742,main_code_743,main_code_744,main_code_745,main_code_746,main_code_747,main_code_748,main_code_749,main_code_750,main_code_751]

theorem subdivision_setup_prefix_controls {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (b : ℕ)
    (hpc : s.pc=mainPC 720) (hs : s.status=.running) (hp : s.precision=some b)
    (i : ℕ) (hi : i<33) :
    (runFrom mainProgram A tape s i).pc=mainPC ⟨720+i,by omega⟩ ∧
      (runFrom mainProgram A tape s i).status=.running ∧
      (runFrom mainProgram A tape s i).precision=some b := by
  induction i with
  | zero => exact ⟨hpc,hs,hp⟩
  | succ i ih =>
    have previous:=ih (by omega)
    have bound : i<32 := by omega
    have next:=subdivision_setup_step_controls A tape (runFrom mainProgram A tape s i)
      b ⟨i,bound⟩ previous.1 previous.2.1 previous.2.2
    refine ⟨next.1.trans ?_,next.2⟩
    apply congrArg mainPC
    apply Fin.ext
    dsimp only
    omega

theorem main_subdivision_setup_trace_zero {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (b : ℕ)
    (hpc : s.pc=mainPC 720) (hs : s.status=.running) (hp : s.precision=some b) :
    traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape s 33=0 := by
  unfold traceSum
  apply Finset.sum_eq_zero
  intro i hi
  have controls:=subdivision_setup_prefix_controls A tape s b hpc hs hp i (Finset.mem_range.mp hi)
  have avoids : (runFrom mainProgram A tape s i).pc≠mainEmbedding_9.labels 4439 := by
    rw [controls.1]
    exact main_control_misses_range_descriptor _
  change AdaptiveHistory.rangeRequestCharge (mainRangeRequest (runFrom mainProgram A tape s i))=0
  rw [main_range_request_elsewhere _ (Or.inr avoids)]
  rfl

end SchurFormal.MainProof
