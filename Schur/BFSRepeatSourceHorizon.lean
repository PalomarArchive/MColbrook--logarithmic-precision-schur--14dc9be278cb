module
public import Schur.BFSRepeatSourceInduction
public import Schur.SubdivisionLevelPrefixes
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

/-- Each successful source prefix has an actual controller time. The ready
state precedes the scalar/depth tests, so a candidate request can be reached
without assuming success of that candidate's future packet. -/
theorem repeat_realizes_level_prefix_before {inputOrder cap n : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (initial : State n) (D levelBudget : ℕ)
    (Ready : ℕ → State n → MachineState (repeatProgram k) → Prop)
    (step : ∀j value next s,j<D → Ready j value s → allScalar value.nodes=false →
      levelValue tape p (levelHorizontal j) value=some next →
      ∃T≤levelBudget,Ready (j+1) next (runFrom (repeatProgram k) A tape s T))
    (s : MachineState (repeatProgram k)) (ready : Ready 0 initial s)
    (j : ℕ) (value : State n) (path : LevelPrefix tape p initial j value) (bound : j≤D) :
    ∃T≤j*levelBudget,Ready j value (runFrom (repeatProgram k) A tape s T) := by
  induction path with
  | initial => exact ⟨0,by omega,ready⟩
  | @step j value next previous nonscalar execution ih =>
    obtain ⟨first,hfirst,rep⟩:=ih (by omega)
    obtain ⟨rest,hrest,nextRep⟩:=step j value next _ (by omega) rep nonscalar execution
    refine ⟨first+rest,?_,?_⟩
    · nlinarith only [hfirst,hrest]
    · rw [runFrom_add]
      exact nextRep

/-- The unchanged source recursion and actual early-exit controller agree on
every successful source run, once the concrete one-level port is supplied. -/
theorem repeat_iterate_some_before {inputOrder cap n : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (D levelBudget : ℕ)
    (Ready : ℕ → State n → MachineState (repeatProgram k) → Prop)
    (control : ∀j value s,Ready j value s →
      s.pc=repeatLabel k 4 (by decide) ∧ s.status=.running ∧ s.naturals 23=0 ∧
        ((s.naturals 8=s.naturals 0) ↔ allScalar value.nodes=true))
    (step : ∀j value next s,j<D → Ready j value s → allScalar value.nodes=false →
      levelValue tape p (levelHorizontal j) value=some next →
      ∃T≤levelBudget,Ready (j+1) next (runFrom (repeatProgram k) A tape s T))
    (fuel j : ℕ) (value final : State n) (s : MachineState (repeatProgram k))
    (ready : Ready j value s) (success : iterateLevels tape p fuel j value=some final)
    (span : j+fuel≤D) :
    ∃T≤fuel*levelBudget+1,
      let out:=runFrom (repeatProgram k) A tape s T
      out.pc=repeatLabel k 19 (by decide) ∧ out.status=.running ∧ out.naturals 23=0 ∧
        ∃last q,Ready last final q ∧ out={q with pc:=repeatLabel k 19 (by decide)} := by
  induction fuel generalizing j value s with
  | zero =>
    have scalar:allScalar value.nodes=true:=by
      cases h:allScalar value.nodes <;> simp [iterateLevels,h] at success ⊢
    have same:value=final:=by simpa [iterateLevels,scalar] using success
    subst final
    obtain ⟨pc,hs,flag,criterion⟩:=control j value s ready
    have selected:s.naturals 8=s.naturals 0:=criterion.mpr scalar
    have execution:runFrom (repeatProgram k) A tape s 1={s with pc:=repeatLabel k 19 (by decide)}:=by
      rw [scalar_test_steps k A tape s pc hs]
      simp only [scalarTestAfter,ite_eq_left selected]
    refine ⟨1,by omega,?_⟩
    rw [execution]
    exact ⟨rfl,hs,flag,j,s,ready,rfl⟩
  | succ fuel ih =>
    cases scalar:allScalar value.nodes with
    | true =>
      have same:value=final:=by simpa [iterateLevels,scalar] using success
      subst final
      obtain ⟨pc,hs,flag,criterion⟩:=control j value s ready
      have selected:s.naturals 8=s.naturals 0:=criterion.mpr scalar
      have execution:runFrom (repeatProgram k) A tape s 1={s with pc:=repeatLabel k 19 (by decide)}:=by
        rw [scalar_test_steps k A tape s pc hs]
        simp only [scalarTestAfter,ite_eq_left selected]
      refine ⟨1,by omega,?_⟩
      rw [execution]
      exact ⟨rfl,hs,flag,j,s,ready,rfl⟩
    | false =>
      simp only [iterateLevels,scalar,Bool.false_eq_true,ite_false,optionDo_some_iff] at success
      obtain ⟨next,nextSome,remaining⟩:=success
      obtain ⟨first,hfirst,nextRep⟩:=step j value next s (by omega) ready scalar nextSome
      obtain ⟨rest,hrest,done⟩:=ih (j+1) next _ nextRep remaining (by omega)
      refine ⟨first+rest,?_,?_⟩
      · nlinarith only [hfirst,hrest]
      · rw [runFrom_add]
        exact done

end SchurFormal.BFSRepeatVM
