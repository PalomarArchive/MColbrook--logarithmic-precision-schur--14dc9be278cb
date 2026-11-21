module
public import Schur.MainInitialAllPaths
public import Schur.MainSubdivisionAllPathsReturn
public import Schur.MainAllPathWorkPadding
public import Schur.MainHaltAssembly
public section
namespace SchurFormal.MainVM
open Operational ExplicitSchedule ControlGrowth BFSLevelVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

theorem main_all_paths_halt_of_subdivision {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (kd kp:ℕ) (hv:Valid n kd kp)
    (hcap:mainWorkCap n kd kp≤cap)
    (subdivision:∀s:MachineState mainProgram,
      MainRootConfiguration (n:=n) tape s kd kp →
      I0Memory n (requestedPrecision n kd kp) s.memory →
      (∀r,s.naturals r≤mainNativeEnvelope n kd kp) →
      ∃steps≤33+(requestParameters n kd kp).D*
          (allPathsLevelBudget (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)) n+7)+8,
        MainSubdivisionAllPathsReturn (runFrom mainProgram A tape s steps) n kd kp ∧
        (∀r,(runFrom mainProgram A tape s steps).naturals r≤mainNativeEnvelope n kd kp) ∧
        ∀t,t≤steps → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^256)):
    ∃steps≤mainWorkCap n kd kp,∃base,
      (execution mainProgram A kd kp tape steps).status=.halted base ∧
      (execution mainProgram A kd kp tape steps).precision=some (requestedPrecision n kd kp) ∧
      UpperTriangular (representedOutput (n:=n) (execution mainProgram A kd kp tape steps)).2 ∧
      ∀t,t≤steps → ∀r,(execution mainProgram A kd kp tape t).naturals r≤mainNativeEnvelope n kd kp^(2^256):=by
  let M:=mainNativeEnvelope n kd kp
  let initial:=SchurFormal.initialState mainProgram n kd kp
  have hM:1≤M:=by have four:=(main_envelope_basic n kd kp hv).1;omega
  have initFit:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap:=
    (main_work_cap_initial_packet n kd kp hv.1).trans hcap
  obtain ⟨TI,hTI,precision,exceptional,outcome,native,initialThrough⟩:=
    main_initial_all_paths tape A kd kp hv initFit
  let u:=runFrom mainProgram A tape initial TI
  have wideInitial:∀t,t≤TI → ∀r,(runFrom mainProgram A tape initial t).naturals r≤M^(2^256):=by
    intro t ht r
    exact (initialThrough t ht r).trans (Nat.pow_le_pow_right hM (by decide))
  have padding:=main_all_paths_total_work_padding n kd kp
  rcases outcome with stopped|ready
  · refine ⟨TI,by omega,0,?_,?_,?_,?_⟩
    · rw [execution_eq_runFrom_initial];exact stopped.1
    · rw [execution_eq_runFrom_initial];exact precision
    · rw [execution_eq_runFrom_initial,stopped.2]
      intro i j _
      rfl
    · intro t ht r
      rw [execution_eq_runFrom_initial]
      exact wideInitial t ht r
  · obtain ⟨TS,hTS,returned,subNat,subThrough⟩:=subdivision u ready exceptional native
    let v:=runFrom mainProgram A tape u TS
    obtain ⟨TF,hTF,base,halt,finalPrecision,tri,_,finalThrough⟩:=main_finish_all_paths A tape v kd kp hv returned subNat
    have wideFinal:∀t,t≤TF → ∀r,(runFrom mainProgram A tape v t).naturals r≤M^(2^256):=by
      intro t ht r
      exact (finalThrough t ht r).trans (Nat.pow_le_pow_right hM (by decide))
    have tail:=prefix_naturals_append A tape u v TS TF (M^(2^256)) rfl subThrough wideFinal
    have whole:=prefix_naturals_append A tape initial u TI (TS+TF) (M^(2^256)) rfl wideInitial tail
    have execution:execution mainProgram A kd kp tape (TI+(TS+TF))=runFrom mainProgram A tape v TF:=by
      rw [execution_eq_runFrom_initial,runFrom_add,runFrom_add]
    refine ⟨TI+(TS+TF),by omega,base,?_,?_,?_,?_⟩
    · rw [execution];exact halt
    · rw [execution];exact finalPrecision
    · rw [execution];exact tri
    · intro t ht r
      rw [execution_eq_runFrom_initial]
      exact whole t ht r

end SchurFormal.MainVM
