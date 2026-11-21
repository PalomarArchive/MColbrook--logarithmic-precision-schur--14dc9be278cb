module
public import Schur.MainBeforeTraceZero
public import Schur.MainFormationRunControl
public section
namespace SchurFormal.MainProof
open MainVM Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

theorem main_control_misses_range_descriptor (i : Fin 1024) :
    mainPC i≠mainEmbedding_9.labels 4439 := by
  intro equal
  have value:=congrArg Fin.val equal
  change i.val=familyLabelStart mainSources 9+4439 at value
  have idx:=i.isLt
  dsimp only [familyLabelStart] at value
  omega

theorem main_block_before_range (j : Fin 11) (earlier : j.val<9)
    (i : Fin ((mainSources j).extraLabels+1)) :
    ¬AfterRangeLabel ((mainBlock j).labels i) := by
  have idx:=i.isLt
  have width:=family_label_width mainSources j
  have mul:=Nat.mul_le_mul_right (familyLabelWidth mainSources) (show j.val+1≤9 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at mul
  change ¬((850 ≤ familyLabelStart mainSources j+i.val ∧
      familyLabelStart mainSources j+i.val<1024) ∨
    familyLabelStart mainSources 9≤familyLabelStart mainSources j+i.val)
  dsimp only [familyLabelStart]
  omega

theorem main_control_before_range (i : Fin 1024) (earlier : i.val<850) :
    ¬AfterRangeLabel (mainPC i) := by
  change ¬((850 ≤ i.val ∧ i.val < 1024) ∨ familyLabelStart mainSources 9 ≤ i.val)
  dsimp only [familyLabelStart]
  omega

theorem main_formation_finish_trace_zero {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (hpc : s.pc=mainEmbedding_6.labels 900)
    (running : s.status=.running) :
    traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape s 3=0 := by
  have returnCode : mainProgram.code (mainEmbedding_6.labels 900)=.jump (mainPC 620) :=
    main_return_code_6
  unfold traceSum
  apply Finset.sum_eq_zero
  intro i hi
  have small : i<3:=Finset.mem_range.mp hi
  have avoids : (runFrom mainProgram A tape s i).pc≠mainEmbedding_9.labels 4439 := by
    interval_cases i
    · change s.pc≠mainEmbedding_9.labels 4439
      rw [hpc]
      exact main_blocks_disjoint 6 9 (by decide) 900 4439
    · have location : (runFrom mainProgram A tape s 1).pc=mainPC 620 := by
        simp [runFrom,transition,hpc,running,returnCode]
      rw [location]
      exact main_control_misses_range_descriptor 620
    · by_cases same : s.naturals (mainN 143)=s.naturals (cacheN 0)
      · have location : (runFrom mainProgram A tape s 2).pc=mainPC 621 := by
          simp [runFrom,transition,hpc,running,returnCode,main_code_620,same]
        rw [location]
        exact main_control_misses_range_descriptor 621
      · have location : (runFrom mainProgram A tape s 2).pc=mainPC 940 := by
          simp [runFrom,transition,hpc,running,returnCode,main_code_620,same]
        rw [location]
        exact main_control_misses_range_descriptor 940
  change AdaptiveHistory.rangeRequestCharge (mainRangeRequest (runFrom mainProgram A tape s i))=0
  rw [main_range_request_elsewhere _ (Or.inr avoids)]
  rfl

end SchurFormal.MainProof
