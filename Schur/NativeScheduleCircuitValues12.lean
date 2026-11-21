module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node363_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs363 i)) node363.formula =
      eval args node363.meaning := by
  intro args
  rfl

theorem node363_sources :
    (fun i => table (node363.sources i)) = sourceExprs363 := by
  funext i
  fin_cases i <;> rfl

theorem node363_local (args : Fin 3 → ℕ) :
    node363.evaluate (fun r => eval args (table r)) = eval args node363.meaning := by
  change eval (fun i => eval args (table (node363.sources i))) node363.formula = _
  have h : (fun i => eval args (table (node363.sources i))) =
      (fun i => eval args (sourceExprs363 i)) := by
    funext i
    rw [congrFun node363_sources i]
  rw [h]
  exact node363_value args

theorem node364_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs364 i)) node364.formula =
      eval args node364.meaning := by
  intro args
  rfl

theorem node364_sources :
    (fun i => table (node364.sources i)) = sourceExprs364 := by
  funext i
  fin_cases i <;> rfl

theorem node364_local (args : Fin 3 → ℕ) :
    node364.evaluate (fun r => eval args (table r)) = eval args node364.meaning := by
  change eval (fun i => eval args (table (node364.sources i))) node364.formula = _
  have h : (fun i => eval args (table (node364.sources i))) =
      (fun i => eval args (sourceExprs364 i)) := by
    funext i
    rw [congrFun node364_sources i]
  rw [h]
  exact node364_value args

theorem node365_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs365 i)) node365.formula =
      eval args node365.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning363 ≤ eval args meaning333 then 1 else 0 : ℕ) then eval args meaning190 else eval args meaning81) = (if eval args meaning363 ≤ eval args meaning333 then eval args meaning190 else eval args meaning81)
  exact select_flag_value _ _ _ _

theorem node365_sources :
    (fun i => table (node365.sources i)) = sourceExprs365 := by
  funext i
  fin_cases i <;> rfl

theorem node365_local (args : Fin 3 → ℕ) :
    node365.evaluate (fun r => eval args (table r)) = eval args node365.meaning := by
  change eval (fun i => eval args (table (node365.sources i))) node365.formula = _
  have h : (fun i => eval args (table (node365.sources i))) =
      (fun i => eval args (sourceExprs365 i)) := by
    funext i
    rw [congrFun node365_sources i]
  rw [h]
  exact node365_value args

theorem node366_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs366 i)) node366.formula =
      eval args node366.meaning := by
  intro args
  rfl

theorem node366_sources :
    (fun i => table (node366.sources i)) = sourceExprs366 := by
  funext i
  fin_cases i <;> rfl

theorem node366_local (args : Fin 3 → ℕ) :
    node366.evaluate (fun r => eval args (table r)) = eval args node366.meaning := by
  change eval (fun i => eval args (table (node366.sources i))) node366.formula = _
  have h : (fun i => eval args (table (node366.sources i))) =
      (fun i => eval args (sourceExprs366 i)) := by
    funext i
    rw [congrFun node366_sources i]
  rw [h]
  exact node366_value args

theorem node367_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs367 i)) node367.formula =
      eval args node367.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning363 ≤ eval args meaning333 then 1 else 0 : ℕ) then eval args meaning3 else eval args meaning3) = (if eval args meaning363 ≤ eval args meaning333 then eval args meaning3 else eval args meaning3)
  exact select_flag_value _ _ _ _

theorem node367_sources :
    (fun i => table (node367.sources i)) = sourceExprs367 := by
  funext i
  fin_cases i <;> rfl

theorem node367_local (args : Fin 3 → ℕ) :
    node367.evaluate (fun r => eval args (table r)) = eval args node367.meaning := by
  change eval (fun i => eval args (table (node367.sources i))) node367.formula = _
  have h : (fun i => eval args (table (node367.sources i))) =
      (fun i => eval args (sourceExprs367 i)) := by
    funext i
    rw [congrFun node367_sources i]
  rw [h]
  exact node367_value args

theorem node368_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs368 i)) node368.formula =
      eval args node368.meaning := by
  intro args
  rfl

theorem node368_sources :
    (fun i => table (node368.sources i)) = sourceExprs368 := by
  funext i
  fin_cases i <;> rfl

theorem node368_local (args : Fin 3 → ℕ) :
    node368.evaluate (fun r => eval args (table r)) = eval args node368.meaning := by
  change eval (fun i => eval args (table (node368.sources i))) node368.formula = _
  have h : (fun i => eval args (table (node368.sources i))) =
      (fun i => eval args (sourceExprs368 i)) := by
    funext i
    rw [congrFun node368_sources i]
  rw [h]
  exact node368_value args

theorem node369_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs369 i)) node369.formula =
      eval args node369.meaning := by
  intro args
  rfl

theorem node369_sources :
    (fun i => table (node369.sources i)) = sourceExprs369 := by
  funext i
  fin_cases i <;> rfl

theorem node369_local (args : Fin 3 → ℕ) :
    node369.evaluate (fun r => eval args (table r)) = eval args node369.meaning := by
  change eval (fun i => eval args (table (node369.sources i))) node369.formula = _
  have h : (fun i => eval args (table (node369.sources i))) =
      (fun i => eval args (sourceExprs369 i)) := by
    funext i
    rw [congrFun node369_sources i]
  rw [h]
  exact node369_value args

theorem node370_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs370 i)) node370.formula =
      eval args node370.meaning := by
  intro args
  rfl

theorem node370_sources :
    (fun i => table (node370.sources i)) = sourceExprs370 := by
  funext i
  fin_cases i <;> rfl

theorem node370_local (args : Fin 3 → ℕ) :
    node370.evaluate (fun r => eval args (table r)) = eval args node370.meaning := by
  change eval (fun i => eval args (table (node370.sources i))) node370.formula = _
  have h : (fun i => eval args (table (node370.sources i))) =
      (fun i => eval args (sourceExprs370 i)) := by
    funext i
    rw [congrFun node370_sources i]
  rw [h]
  exact node370_value args

theorem node371_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs371 i)) node371.formula =
      eval args node371.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning368 ≤ eval args meaning369 then 1 else 0 : ℕ) then eval args meaning365 else eval args meaning129) = (if eval args meaning368 ≤ eval args meaning369 then eval args meaning365 else eval args meaning129)
  exact select_flag_value _ _ _ _

theorem node371_sources :
    (fun i => table (node371.sources i)) = sourceExprs371 := by
  funext i
  fin_cases i <;> rfl

theorem node371_local (args : Fin 3 → ℕ) :
    node371.evaluate (fun r => eval args (table r)) = eval args node371.meaning := by
  change eval (fun i => eval args (table (node371.sources i))) node371.formula = _
  have h : (fun i => eval args (table (node371.sources i))) =
      (fun i => eval args (sourceExprs371 i)) := by
    funext i
    rw [congrFun node371_sources i]
  rw [h]
  exact node371_value args

theorem node372_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs372 i)) node372.formula =
      eval args node372.meaning := by
  intro args
  rfl

theorem node372_sources :
    (fun i => table (node372.sources i)) = sourceExprs372 := by
  funext i
  fin_cases i <;> rfl

theorem node372_local (args : Fin 3 → ℕ) :
    node372.evaluate (fun r => eval args (table r)) = eval args node372.meaning := by
  change eval (fun i => eval args (table (node372.sources i))) node372.formula = _
  have h : (fun i => eval args (table (node372.sources i))) =
      (fun i => eval args (sourceExprs372 i)) := by
    funext i
    rw [congrFun node372_sources i]
  rw [h]
  exact node372_value args

theorem node373_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs373 i)) node373.formula =
      eval args node373.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning368 ≤ eval args meaning369 then 1 else 0 : ℕ) then eval args meaning367 else eval args meaning127) = (if eval args meaning368 ≤ eval args meaning369 then eval args meaning367 else eval args meaning127)
  exact select_flag_value _ _ _ _

theorem node373_sources :
    (fun i => table (node373.sources i)) = sourceExprs373 := by
  funext i
  fin_cases i <;> rfl

theorem node373_local (args : Fin 3 → ℕ) :
    node373.evaluate (fun r => eval args (table r)) = eval args node373.meaning := by
  change eval (fun i => eval args (table (node373.sources i))) node373.formula = _
  have h : (fun i => eval args (table (node373.sources i))) =
      (fun i => eval args (sourceExprs373 i)) := by
    funext i
    rw [congrFun node373_sources i]
  rw [h]
  exact node373_value args

theorem node374_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs374 i)) node374.formula =
      eval args node374.meaning := by
  intro args
  rfl

theorem node374_sources :
    (fun i => table (node374.sources i)) = sourceExprs374 := by
  funext i
  fin_cases i <;> rfl

theorem node374_local (args : Fin 3 → ℕ) :
    node374.evaluate (fun r => eval args (table r)) = eval args node374.meaning := by
  change eval (fun i => eval args (table (node374.sources i))) node374.formula = _
  have h : (fun i => eval args (table (node374.sources i))) =
      (fun i => eval args (sourceExprs374 i)) := by
    funext i
    rw [congrFun node374_sources i]
  rw [h]
  exact node374_value args

theorem node375_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs375 i)) node375.formula =
      eval args node375.meaning := by
  intro args
  rfl

theorem node375_sources :
    (fun i => table (node375.sources i)) = sourceExprs375 := by
  funext i
  fin_cases i <;> rfl

theorem node375_local (args : Fin 3 → ℕ) :
    node375.evaluate (fun r => eval args (table r)) = eval args node375.meaning := by
  change eval (fun i => eval args (table (node375.sources i))) node375.formula = _
  have h : (fun i => eval args (table (node375.sources i))) =
      (fun i => eval args (sourceExprs375 i)) := by
    funext i
    rw [congrFun node375_sources i]
  rw [h]
  exact node375_value args

theorem node376_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs376 i)) node376.formula =
      eval args node376.meaning := by
  intro args
  rfl

theorem node376_sources :
    (fun i => table (node376.sources i)) = sourceExprs376 := by
  funext i
  fin_cases i <;> rfl

theorem node376_local (args : Fin 3 → ℕ) :
    node376.evaluate (fun r => eval args (table r)) = eval args node376.meaning := by
  change eval (fun i => eval args (table (node376.sources i))) node376.formula = _
  have h : (fun i => eval args (table (node376.sources i))) =
      (fun i => eval args (sourceExprs376 i)) := by
    funext i
    rw [congrFun node376_sources i]
  rw [h]
  exact node376_value args

theorem node377_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs377 i)) node377.formula =
      eval args node377.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning374 ≤ eval args meaning375 then 1 else 0 : ℕ) then eval args meaning371 else eval args meaning147) = (if eval args meaning374 ≤ eval args meaning375 then eval args meaning371 else eval args meaning147)
  exact select_flag_value _ _ _ _

theorem node377_sources :
    (fun i => table (node377.sources i)) = sourceExprs377 := by
  funext i
  fin_cases i <;> rfl

theorem node377_local (args : Fin 3 → ℕ) :
    node377.evaluate (fun r => eval args (table r)) = eval args node377.meaning := by
  change eval (fun i => eval args (table (node377.sources i))) node377.formula = _
  have h : (fun i => eval args (table (node377.sources i))) =
      (fun i => eval args (sourceExprs377 i)) := by
    funext i
    rw [congrFun node377_sources i]
  rw [h]
  exact node377_value args

theorem node378_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs378 i)) node378.formula =
      eval args node378.meaning := by
  intro args
  rfl

theorem node378_sources :
    (fun i => table (node378.sources i)) = sourceExprs378 := by
  funext i
  fin_cases i <;> rfl

theorem node378_local (args : Fin 3 → ℕ) :
    node378.evaluate (fun r => eval args (table r)) = eval args node378.meaning := by
  change eval (fun i => eval args (table (node378.sources i))) node378.formula = _
  have h : (fun i => eval args (table (node378.sources i))) =
      (fun i => eval args (sourceExprs378 i)) := by
    funext i
    rw [congrFun node378_sources i]
  rw [h]
  exact node378_value args

theorem node379_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs379 i)) node379.formula =
      eval args node379.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning374 ≤ eval args meaning375 then 1 else 0 : ℕ) then eval args meaning373 else eval args meaning145) = (if eval args meaning374 ≤ eval args meaning375 then eval args meaning373 else eval args meaning145)
  exact select_flag_value _ _ _ _

theorem node379_sources :
    (fun i => table (node379.sources i)) = sourceExprs379 := by
  funext i
  fin_cases i <;> rfl

theorem node379_local (args : Fin 3 → ℕ) :
    node379.evaluate (fun r => eval args (table r)) = eval args node379.meaning := by
  change eval (fun i => eval args (table (node379.sources i))) node379.formula = _
  have h : (fun i => eval args (table (node379.sources i))) =
      (fun i => eval args (sourceExprs379 i)) := by
    funext i
    rw [congrFun node379_sources i]
  rw [h]
  exact node379_value args

theorem node380_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs380 i)) node380.formula =
      eval args node380.meaning := by
  intro args
  rfl

theorem node380_sources :
    (fun i => table (node380.sources i)) = sourceExprs380 := by
  funext i
  fin_cases i <;> rfl

theorem node380_local (args : Fin 3 → ℕ) :
    node380.evaluate (fun r => eval args (table r)) = eval args node380.meaning := by
  change eval (fun i => eval args (table (node380.sources i))) node380.formula = _
  have h : (fun i => eval args (table (node380.sources i))) =
      (fun i => eval args (sourceExprs380 i)) := by
    funext i
    rw [congrFun node380_sources i]
  rw [h]
  exact node380_value args

theorem node381_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs381 i)) node381.formula =
      eval args node381.meaning := by
  intro args
  rfl

theorem node381_sources :
    (fun i => table (node381.sources i)) = sourceExprs381 := by
  funext i
  fin_cases i <;> rfl

theorem node381_local (args : Fin 3 → ℕ) :
    node381.evaluate (fun r => eval args (table r)) = eval args node381.meaning := by
  change eval (fun i => eval args (table (node381.sources i))) node381.formula = _
  have h : (fun i => eval args (table (node381.sources i))) =
      (fun i => eval args (sourceExprs381 i)) := by
    funext i
    rw [congrFun node381_sources i]
  rw [h]
  exact node381_value args

theorem node382_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs382 i)) node382.formula =
      eval args node382.meaning := by
  intro args
  rfl

theorem node382_sources :
    (fun i => table (node382.sources i)) = sourceExprs382 := by
  funext i
  fin_cases i <;> rfl

theorem node382_local (args : Fin 3 → ℕ) :
    node382.evaluate (fun r => eval args (table r)) = eval args node382.meaning := by
  change eval (fun i => eval args (table (node382.sources i))) node382.formula = _
  have h : (fun i => eval args (table (node382.sources i))) =
      (fun i => eval args (sourceExprs382 i)) := by
    funext i
    rw [congrFun node382_sources i]
  rw [h]
  exact node382_value args

theorem node383_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs383 i)) node383.formula =
      eval args node383.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning380 ≤ eval args meaning381 then 1 else 0 : ℕ) then eval args meaning377 else eval args meaning172) = (if eval args meaning380 ≤ eval args meaning381 then eval args meaning377 else eval args meaning172)
  exact select_flag_value _ _ _ _

theorem node383_sources :
    (fun i => table (node383.sources i)) = sourceExprs383 := by
  funext i
  fin_cases i <;> rfl

theorem node383_local (args : Fin 3 → ℕ) :
    node383.evaluate (fun r => eval args (table r)) = eval args node383.meaning := by
  change eval (fun i => eval args (table (node383.sources i))) node383.formula = _
  have h : (fun i => eval args (table (node383.sources i))) =
      (fun i => eval args (sourceExprs383 i)) := by
    funext i
    rw [congrFun node383_sources i]
  rw [h]
  exact node383_value args

theorem node384_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs384 i)) node384.formula =
      eval args node384.meaning := by
  intro args
  rfl

theorem node384_sources :
    (fun i => table (node384.sources i)) = sourceExprs384 := by
  funext i
  fin_cases i <;> rfl

theorem node384_local (args : Fin 3 → ℕ) :
    node384.evaluate (fun r => eval args (table r)) = eval args node384.meaning := by
  change eval (fun i => eval args (table (node384.sources i))) node384.formula = _
  have h : (fun i => eval args (table (node384.sources i))) =
      (fun i => eval args (sourceExprs384 i)) := by
    funext i
    rw [congrFun node384_sources i]
  rw [h]
  exact node384_value args

theorem node385_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs385 i)) node385.formula =
      eval args node385.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning380 ≤ eval args meaning381 then 1 else 0 : ℕ) then eval args meaning379 else eval args meaning170) = (if eval args meaning380 ≤ eval args meaning381 then eval args meaning379 else eval args meaning170)
  exact select_flag_value _ _ _ _

theorem node385_sources :
    (fun i => table (node385.sources i)) = sourceExprs385 := by
  funext i
  fin_cases i <;> rfl

theorem node385_local (args : Fin 3 → ℕ) :
    node385.evaluate (fun r => eval args (table r)) = eval args node385.meaning := by
  change eval (fun i => eval args (table (node385.sources i))) node385.formula = _
  have h : (fun i => eval args (table (node385.sources i))) =
      (fun i => eval args (sourceExprs385 i)) := by
    funext i
    rw [congrFun node385_sources i]
  rw [h]
  exact node385_value args

theorem node386_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs386 i)) node386.formula =
      eval args node386.meaning := by
  intro args
  rfl

theorem node386_sources :
    (fun i => table (node386.sources i)) = sourceExprs386 := by
  funext i
  fin_cases i <;> rfl

theorem node386_local (args : Fin 3 → ℕ) :
    node386.evaluate (fun r => eval args (table r)) = eval args node386.meaning := by
  change eval (fun i => eval args (table (node386.sources i))) node386.formula = _
  have h : (fun i => eval args (table (node386.sources i))) =
      (fun i => eval args (sourceExprs386 i)) := by
    funext i
    rw [congrFun node386_sources i]
  rw [h]
  exact node386_value args

theorem node387_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs387 i)) node387.formula =
      eval args node387.meaning := by
  intro args
  rfl

theorem node387_sources :
    (fun i => table (node387.sources i)) = sourceExprs387 := by
  funext i
  fin_cases i <;> rfl

theorem node387_local (args : Fin 3 → ℕ) :
    node387.evaluate (fun r => eval args (table r)) = eval args node387.meaning := by
  change eval (fun i => eval args (table (node387.sources i))) node387.formula = _
  have h : (fun i => eval args (table (node387.sources i))) =
      (fun i => eval args (sourceExprs387 i)) := by
    funext i
    rw [congrFun node387_sources i]
  rw [h]
  exact node387_value args

theorem node388_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs388 i)) node388.formula =
      eval args node388.meaning := by
  intro args
  rfl

theorem node388_sources :
    (fun i => table (node388.sources i)) = sourceExprs388 := by
  funext i
  fin_cases i <;> rfl

theorem node388_local (args : Fin 3 → ℕ) :
    node388.evaluate (fun r => eval args (table r)) = eval args node388.meaning := by
  change eval (fun i => eval args (table (node388.sources i))) node388.formula = _
  have h : (fun i => eval args (table (node388.sources i))) =
      (fun i => eval args (sourceExprs388 i)) := by
    funext i
    rw [congrFun node388_sources i]
  rw [h]
  exact node388_value args

theorem node389_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs389 i)) node389.formula =
      eval args node389.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning386 ≤ eval args meaning387 then 1 else 0 : ℕ) then eval args meaning383 else eval args meaning133) = (if eval args meaning386 ≤ eval args meaning387 then eval args meaning383 else eval args meaning133)
  exact select_flag_value _ _ _ _

theorem node389_sources :
    (fun i => table (node389.sources i)) = sourceExprs389 := by
  funext i
  fin_cases i <;> rfl

theorem node389_local (args : Fin 3 → ℕ) :
    node389.evaluate (fun r => eval args (table r)) = eval args node389.meaning := by
  change eval (fun i => eval args (table (node389.sources i))) node389.formula = _
  have h : (fun i => eval args (table (node389.sources i))) =
      (fun i => eval args (sourceExprs389 i)) := by
    funext i
    rw [congrFun node389_sources i]
  rw [h]
  exact node389_value args

theorem node390_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs390 i)) node390.formula =
      eval args node390.meaning := by
  intro args
  rfl

theorem node390_sources :
    (fun i => table (node390.sources i)) = sourceExprs390 := by
  funext i
  fin_cases i <;> rfl

theorem node390_local (args : Fin 3 → ℕ) :
    node390.evaluate (fun r => eval args (table r)) = eval args node390.meaning := by
  change eval (fun i => eval args (table (node390.sources i))) node390.formula = _
  have h : (fun i => eval args (table (node390.sources i))) =
      (fun i => eval args (sourceExprs390 i)) := by
    funext i
    rw [congrFun node390_sources i]
  rw [h]
  exact node390_value args

theorem node391_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs391 i)) node391.formula =
      eval args node391.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning386 ≤ eval args meaning387 then 1 else 0 : ℕ) then eval args meaning385 else eval args meaning3) = (if eval args meaning386 ≤ eval args meaning387 then eval args meaning385 else eval args meaning3)
  exact select_flag_value _ _ _ _

theorem node391_sources :
    (fun i => table (node391.sources i)) = sourceExprs391 := by
  funext i
  fin_cases i <;> rfl

theorem node391_local (args : Fin 3 → ℕ) :
    node391.evaluate (fun r => eval args (table r)) = eval args node391.meaning := by
  change eval (fun i => eval args (table (node391.sources i))) node391.formula = _
  have h : (fun i => eval args (table (node391.sources i))) =
      (fun i => eval args (sourceExprs391 i)) := by
    funext i
    rw [congrFun node391_sources i]
  rw [h]
  exact node391_value args

theorem node392_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs392 i)) node392.formula =
      eval args node392.meaning := by
  intro args
  rfl

theorem node392_sources :
    (fun i => table (node392.sources i)) = sourceExprs392 := by
  funext i
  fin_cases i <;> rfl

theorem node392_local (args : Fin 3 → ℕ) :
    node392.evaluate (fun r => eval args (table r)) = eval args node392.meaning := by
  change eval (fun i => eval args (table (node392.sources i))) node392.formula = _
  have h : (fun i => eval args (table (node392.sources i))) =
      (fun i => eval args (sourceExprs392 i)) := by
    funext i
    rw [congrFun node392_sources i]
  rw [h]
  exact node392_value args

end SchurFormal.NativeSchedule.Circuit
