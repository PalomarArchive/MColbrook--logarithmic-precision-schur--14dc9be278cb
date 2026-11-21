module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node333_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs333 i)) node333.formula =
      eval args node333.meaning := by
  intro args
  rfl

theorem node333_sources :
    (fun i => table (node333.sources i)) = sourceExprs333 := by
  funext i
  fin_cases i <;> rfl

theorem node333_local (args : Fin 3 → ℕ) :
    node333.evaluate (fun r => eval args (table r)) = eval args node333.meaning := by
  change eval (fun i => eval args (table (node333.sources i))) node333.formula = _
  have h : (fun i => eval args (table (node333.sources i))) =
      (fun i => eval args (sourceExprs333 i)) := by
    funext i
    rw [congrFun node333_sources i]
  rw [h]
  exact node333_value args

theorem node334_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs334 i)) node334.formula =
      eval args node334.meaning := by
  intro args
  rfl

theorem node334_sources :
    (fun i => table (node334.sources i)) = sourceExprs334 := by
  funext i
  fin_cases i <;> rfl

theorem node334_local (args : Fin 3 → ℕ) :
    node334.evaluate (fun r => eval args (table r)) = eval args node334.meaning := by
  change eval (fun i => eval args (table (node334.sources i))) node334.formula = _
  have h : (fun i => eval args (table (node334.sources i))) =
      (fun i => eval args (sourceExprs334 i)) := by
    funext i
    rw [congrFun node334_sources i]
  rw [h]
  exact node334_value args

theorem node335_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs335 i)) node335.formula =
      eval args node335.meaning := by
  intro args
  rfl

theorem node335_sources :
    (fun i => table (node335.sources i)) = sourceExprs335 := by
  funext i
  fin_cases i <;> rfl

theorem node335_local (args : Fin 3 → ℕ) :
    node335.evaluate (fun r => eval args (table r)) = eval args node335.meaning := by
  change eval (fun i => eval args (table (node335.sources i))) node335.formula = _
  have h : (fun i => eval args (table (node335.sources i))) =
      (fun i => eval args (sourceExprs335 i)) := by
    funext i
    rw [congrFun node335_sources i]
  rw [h]
  exact node335_value args

theorem node336_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs336 i)) node336.formula =
      eval args node336.meaning := by
  intro args
  rfl

theorem node336_sources :
    (fun i => table (node336.sources i)) = sourceExprs336 := by
  funext i
  fin_cases i <;> rfl

theorem node336_local (args : Fin 3 → ℕ) :
    node336.evaluate (fun r => eval args (table r)) = eval args node336.meaning := by
  change eval (fun i => eval args (table (node336.sources i))) node336.formula = _
  have h : (fun i => eval args (table (node336.sources i))) =
      (fun i => eval args (sourceExprs336 i)) := by
    funext i
    rw [congrFun node336_sources i]
  rw [h]
  exact node336_value args

theorem node337_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs337 i)) node337.formula =
      eval args node337.meaning := by
  intro args
  rfl

theorem node337_sources :
    (fun i => table (node337.sources i)) = sourceExprs337 := by
  funext i
  fin_cases i <;> rfl

theorem node337_local (args : Fin 3 → ℕ) :
    node337.evaluate (fun r => eval args (table r)) = eval args node337.meaning := by
  change eval (fun i => eval args (table (node337.sources i))) node337.formula = _
  have h : (fun i => eval args (table (node337.sources i))) =
      (fun i => eval args (sourceExprs337 i)) := by
    funext i
    rw [congrFun node337_sources i]
  rw [h]
  exact node337_value args

theorem node338_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs338 i)) node338.formula =
      eval args node338.meaning := by
  intro args
  rfl

theorem node338_sources :
    (fun i => table (node338.sources i)) = sourceExprs338 := by
  funext i
  fin_cases i <;> rfl

theorem node338_local (args : Fin 3 → ℕ) :
    node338.evaluate (fun r => eval args (table r)) = eval args node338.meaning := by
  change eval (fun i => eval args (table (node338.sources i))) node338.formula = _
  have h : (fun i => eval args (table (node338.sources i))) =
      (fun i => eval args (sourceExprs338 i)) := by
    funext i
    rw [congrFun node338_sources i]
  rw [h]
  exact node338_value args

theorem node339_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs339 i)) node339.formula =
      eval args node339.meaning := by
  intro args
  rfl

theorem node339_sources :
    (fun i => table (node339.sources i)) = sourceExprs339 := by
  funext i
  fin_cases i <;> rfl

theorem node339_local (args : Fin 3 → ℕ) :
    node339.evaluate (fun r => eval args (table r)) = eval args node339.meaning := by
  change eval (fun i => eval args (table (node339.sources i))) node339.formula = _
  have h : (fun i => eval args (table (node339.sources i))) =
      (fun i => eval args (sourceExprs339 i)) := by
    funext i
    rw [congrFun node339_sources i]
  rw [h]
  exact node339_value args

theorem node340_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs340 i)) node340.formula =
      eval args node340.meaning := by
  intro args
  rfl

theorem node340_sources :
    (fun i => table (node340.sources i)) = sourceExprs340 := by
  funext i
  fin_cases i <;> rfl

theorem node340_local (args : Fin 3 → ℕ) :
    node340.evaluate (fun r => eval args (table r)) = eval args node340.meaning := by
  change eval (fun i => eval args (table (node340.sources i))) node340.formula = _
  have h : (fun i => eval args (table (node340.sources i))) =
      (fun i => eval args (sourceExprs340 i)) := by
    funext i
    rw [congrFun node340_sources i]
  rw [h]
  exact node340_value args

theorem node341_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs341 i)) node341.formula =
      eval args node341.meaning := by
  intro args
  rfl

theorem node341_sources :
    (fun i => table (node341.sources i)) = sourceExprs341 := by
  funext i
  fin_cases i <;> rfl

theorem node341_local (args : Fin 3 → ℕ) :
    node341.evaluate (fun r => eval args (table r)) = eval args node341.meaning := by
  change eval (fun i => eval args (table (node341.sources i))) node341.formula = _
  have h : (fun i => eval args (table (node341.sources i))) =
      (fun i => eval args (sourceExprs341 i)) := by
    funext i
    rw [congrFun node341_sources i]
  rw [h]
  exact node341_value args

theorem node342_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs342 i)) node342.formula =
      eval args node342.meaning := by
  intro args
  rfl

theorem node342_sources :
    (fun i => table (node342.sources i)) = sourceExprs342 := by
  funext i
  fin_cases i <;> rfl

theorem node342_local (args : Fin 3 → ℕ) :
    node342.evaluate (fun r => eval args (table r)) = eval args node342.meaning := by
  change eval (fun i => eval args (table (node342.sources i))) node342.formula = _
  have h : (fun i => eval args (table (node342.sources i))) =
      (fun i => eval args (sourceExprs342 i)) := by
    funext i
    rw [congrFun node342_sources i]
  rw [h]
  exact node342_value args

theorem node343_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs343 i)) node343.formula =
      eval args node343.meaning := by
  intro args
  rfl

theorem node343_sources :
    (fun i => table (node343.sources i)) = sourceExprs343 := by
  funext i
  fin_cases i <;> rfl

theorem node343_local (args : Fin 3 → ℕ) :
    node343.evaluate (fun r => eval args (table r)) = eval args node343.meaning := by
  change eval (fun i => eval args (table (node343.sources i))) node343.formula = _
  have h : (fun i => eval args (table (node343.sources i))) =
      (fun i => eval args (sourceExprs343 i)) := by
    funext i
    rw [congrFun node343_sources i]
  rw [h]
  exact node343_value args

theorem node344_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs344 i)) node344.formula =
      eval args node344.meaning := by
  intro args
  rfl

theorem node344_sources :
    (fun i => table (node344.sources i)) = sourceExprs344 := by
  funext i
  fin_cases i <;> rfl

theorem node344_local (args : Fin 3 → ℕ) :
    node344.evaluate (fun r => eval args (table r)) = eval args node344.meaning := by
  change eval (fun i => eval args (table (node344.sources i))) node344.formula = _
  have h : (fun i => eval args (table (node344.sources i))) =
      (fun i => eval args (sourceExprs344 i)) := by
    funext i
    rw [congrFun node344_sources i]
  rw [h]
  exact node344_value args

theorem node345_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs345 i)) node345.formula =
      eval args node345.meaning := by
  intro args
  rfl

theorem node345_sources :
    (fun i => table (node345.sources i)) = sourceExprs345 := by
  funext i
  fin_cases i <;> rfl

theorem node345_local (args : Fin 3 → ℕ) :
    node345.evaluate (fun r => eval args (table r)) = eval args node345.meaning := by
  change eval (fun i => eval args (table (node345.sources i))) node345.formula = _
  have h : (fun i => eval args (table (node345.sources i))) =
      (fun i => eval args (sourceExprs345 i)) := by
    funext i
    rw [congrFun node345_sources i]
  rw [h]
  exact node345_value args

theorem node346_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs346 i)) node346.formula =
      eval args node346.meaning := by
  intro args
  rfl

theorem node346_sources :
    (fun i => table (node346.sources i)) = sourceExprs346 := by
  funext i
  fin_cases i <;> rfl

theorem node346_local (args : Fin 3 → ℕ) :
    node346.evaluate (fun r => eval args (table r)) = eval args node346.meaning := by
  change eval (fun i => eval args (table (node346.sources i))) node346.formula = _
  have h : (fun i => eval args (table (node346.sources i))) =
      (fun i => eval args (sourceExprs346 i)) := by
    funext i
    rw [congrFun node346_sources i]
  rw [h]
  exact node346_value args

theorem node347_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs347 i)) node347.formula =
      eval args node347.meaning := by
  intro args
  rfl

theorem node347_sources :
    (fun i => table (node347.sources i)) = sourceExprs347 := by
  funext i
  fin_cases i <;> rfl

theorem node347_local (args : Fin 3 → ℕ) :
    node347.evaluate (fun r => eval args (table r)) = eval args node347.meaning := by
  change eval (fun i => eval args (table (node347.sources i))) node347.formula = _
  have h : (fun i => eval args (table (node347.sources i))) =
      (fun i => eval args (sourceExprs347 i)) := by
    funext i
    rw [congrFun node347_sources i]
  rw [h]
  exact node347_value args

theorem node348_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs348 i)) node348.formula =
      eval args node348.meaning := by
  intro args
  rfl

theorem node348_sources :
    (fun i => table (node348.sources i)) = sourceExprs348 := by
  funext i
  fin_cases i <;> rfl

theorem node348_local (args : Fin 3 → ℕ) :
    node348.evaluate (fun r => eval args (table r)) = eval args node348.meaning := by
  change eval (fun i => eval args (table (node348.sources i))) node348.formula = _
  have h : (fun i => eval args (table (node348.sources i))) =
      (fun i => eval args (sourceExprs348 i)) := by
    funext i
    rw [congrFun node348_sources i]
  rw [h]
  exact node348_value args

theorem node349_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs349 i)) node349.formula =
      eval args node349.meaning := by
  intro args
  rfl

theorem node349_sources :
    (fun i => table (node349.sources i)) = sourceExprs349 := by
  funext i
  fin_cases i <;> rfl

theorem node349_local (args : Fin 3 → ℕ) :
    node349.evaluate (fun r => eval args (table r)) = eval args node349.meaning := by
  change eval (fun i => eval args (table (node349.sources i))) node349.formula = _
  have h : (fun i => eval args (table (node349.sources i))) =
      (fun i => eval args (sourceExprs349 i)) := by
    funext i
    rw [congrFun node349_sources i]
  rw [h]
  exact node349_value args

theorem node350_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs350 i)) node350.formula =
      eval args node350.meaning := by
  intro args
  rfl

theorem node350_sources :
    (fun i => table (node350.sources i)) = sourceExprs350 := by
  funext i
  fin_cases i <;> rfl

theorem node350_local (args : Fin 3 → ℕ) :
    node350.evaluate (fun r => eval args (table r)) = eval args node350.meaning := by
  change eval (fun i => eval args (table (node350.sources i))) node350.formula = _
  have h : (fun i => eval args (table (node350.sources i))) =
      (fun i => eval args (sourceExprs350 i)) := by
    funext i
    rw [congrFun node350_sources i]
  rw [h]
  exact node350_value args

theorem node351_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs351 i)) node351.formula =
      eval args node351.meaning := by
  intro args
  rfl

theorem node351_sources :
    (fun i => table (node351.sources i)) = sourceExprs351 := by
  funext i
  fin_cases i <;> rfl

theorem node351_local (args : Fin 3 → ℕ) :
    node351.evaluate (fun r => eval args (table r)) = eval args node351.meaning := by
  change eval (fun i => eval args (table (node351.sources i))) node351.formula = _
  have h : (fun i => eval args (table (node351.sources i))) =
      (fun i => eval args (sourceExprs351 i)) := by
    funext i
    rw [congrFun node351_sources i]
  rw [h]
  exact node351_value args

theorem node352_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs352 i)) node352.formula =
      eval args node352.meaning := by
  intro args
  rfl

theorem node352_sources :
    (fun i => table (node352.sources i)) = sourceExprs352 := by
  funext i
  fin_cases i <;> rfl

theorem node352_local (args : Fin 3 → ℕ) :
    node352.evaluate (fun r => eval args (table r)) = eval args node352.meaning := by
  change eval (fun i => eval args (table (node352.sources i))) node352.formula = _
  have h : (fun i => eval args (table (node352.sources i))) =
      (fun i => eval args (sourceExprs352 i)) := by
    funext i
    rw [congrFun node352_sources i]
  rw [h]
  exact node352_value args

theorem node353_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs353 i)) node353.formula =
      eval args node353.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning348 ≤ eval args meaning351 then 1 else 0 : ℕ) then eval args meaning351 else eval args meaning348) = (if eval args meaning348 ≤ eval args meaning351 then eval args meaning351 else eval args meaning348)
  exact select_flag_value _ _ _ _

theorem node353_sources :
    (fun i => table (node353.sources i)) = sourceExprs353 := by
  funext i
  fin_cases i <;> rfl

theorem node353_local (args : Fin 3 → ℕ) :
    node353.evaluate (fun r => eval args (table r)) = eval args node353.meaning := by
  change eval (fun i => eval args (table (node353.sources i))) node353.formula = _
  have h : (fun i => eval args (table (node353.sources i))) =
      (fun i => eval args (sourceExprs353 i)) := by
    funext i
    rw [congrFun node353_sources i]
  rw [h]
  exact node353_value args

theorem node354_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs354 i)) node354.formula =
      eval args node354.meaning := by
  intro args
  rfl

theorem node354_sources :
    (fun i => table (node354.sources i)) = sourceExprs354 := by
  funext i
  fin_cases i <;> rfl

theorem node354_local (args : Fin 3 → ℕ) :
    node354.evaluate (fun r => eval args (table r)) = eval args node354.meaning := by
  change eval (fun i => eval args (table (node354.sources i))) node354.formula = _
  have h : (fun i => eval args (table (node354.sources i))) =
      (fun i => eval args (sourceExprs354 i)) := by
    funext i
    rw [congrFun node354_sources i]
  rw [h]
  exact node354_value args

theorem node355_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs355 i)) node355.formula =
      eval args node355.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning349 ≤ eval args meaning353 then 1 else 0 : ℕ) then eval args meaning353 else eval args meaning349) = (if eval args meaning349 ≤ eval args meaning353 then eval args meaning353 else eval args meaning349)
  exact select_flag_value _ _ _ _

theorem node355_sources :
    (fun i => table (node355.sources i)) = sourceExprs355 := by
  funext i
  fin_cases i <;> rfl

theorem node355_local (args : Fin 3 → ℕ) :
    node355.evaluate (fun r => eval args (table r)) = eval args node355.meaning := by
  change eval (fun i => eval args (table (node355.sources i))) node355.formula = _
  have h : (fun i => eval args (table (node355.sources i))) =
      (fun i => eval args (sourceExprs355 i)) := by
    funext i
    rw [congrFun node355_sources i]
  rw [h]
  exact node355_value args

theorem node356_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs356 i)) node356.formula =
      eval args node356.meaning := by
  intro args
  rfl

theorem node356_sources :
    (fun i => table (node356.sources i)) = sourceExprs356 := by
  funext i
  fin_cases i <;> rfl

theorem node356_local (args : Fin 3 → ℕ) :
    node356.evaluate (fun r => eval args (table r)) = eval args node356.meaning := by
  change eval (fun i => eval args (table (node356.sources i))) node356.formula = _
  have h : (fun i => eval args (table (node356.sources i))) =
      (fun i => eval args (sourceExprs356 i)) := by
    funext i
    rw [congrFun node356_sources i]
  rw [h]
  exact node356_value args

theorem node357_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs357 i)) node357.formula =
      eval args node357.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning340 ≤ eval args meaning355 then 1 else 0 : ℕ) then eval args meaning355 else eval args meaning340) = (if eval args meaning340 ≤ eval args meaning355 then eval args meaning355 else eval args meaning340)
  exact select_flag_value _ _ _ _

theorem node357_sources :
    (fun i => table (node357.sources i)) = sourceExprs357 := by
  funext i
  fin_cases i <;> rfl

theorem node357_local (args : Fin 3 → ℕ) :
    node357.evaluate (fun r => eval args (table r)) = eval args node357.meaning := by
  change eval (fun i => eval args (table (node357.sources i))) node357.formula = _
  have h : (fun i => eval args (table (node357.sources i))) =
      (fun i => eval args (sourceExprs357 i)) := by
    funext i
    rw [congrFun node357_sources i]
  rw [h]
  exact node357_value args

theorem node358_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs358 i)) node358.formula =
      eval args node358.meaning := by
  intro args
  rfl

theorem node358_sources :
    (fun i => table (node358.sources i)) = sourceExprs358 := by
  funext i
  fin_cases i <;> rfl

theorem node358_local (args : Fin 3 → ℕ) :
    node358.evaluate (fun r => eval args (table r)) = eval args node358.meaning := by
  change eval (fun i => eval args (table (node358.sources i))) node358.formula = _
  have h : (fun i => eval args (table (node358.sources i))) =
      (fun i => eval args (sourceExprs358 i)) := by
    funext i
    rw [congrFun node358_sources i]
  rw [h]
  exact node358_value args

theorem node359_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs359 i)) node359.formula =
      eval args node359.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning328 ≤ eval args meaning357 then 1 else 0 : ℕ) then eval args meaning357 else eval args meaning328) = (if eval args meaning328 ≤ eval args meaning357 then eval args meaning357 else eval args meaning328)
  exact select_flag_value _ _ _ _

theorem node359_sources :
    (fun i => table (node359.sources i)) = sourceExprs359 := by
  funext i
  fin_cases i <;> rfl

theorem node359_local (args : Fin 3 → ℕ) :
    node359.evaluate (fun r => eval args (table r)) = eval args node359.meaning := by
  change eval (fun i => eval args (table (node359.sources i))) node359.formula = _
  have h : (fun i => eval args (table (node359.sources i))) =
      (fun i => eval args (sourceExprs359 i)) := by
    funext i
    rw [congrFun node359_sources i]
  rw [h]
  exact node359_value args

theorem node360_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs360 i)) node360.formula =
      eval args node360.meaning := by
  intro args
  rfl

theorem node360_sources :
    (fun i => table (node360.sources i)) = sourceExprs360 := by
  funext i
  fin_cases i <;> rfl

theorem node360_local (args : Fin 3 → ℕ) :
    node360.evaluate (fun r => eval args (table r)) = eval args node360.meaning := by
  change eval (fun i => eval args (table (node360.sources i))) node360.formula = _
  have h : (fun i => eval args (table (node360.sources i))) =
      (fun i => eval args (sourceExprs360 i)) := by
    funext i
    rw [congrFun node360_sources i]
  rw [h]
  exact node360_value args

theorem node361_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs361 i)) node361.formula =
      eval args node361.meaning := by
  intro args
  rfl

theorem node361_sources :
    (fun i => table (node361.sources i)) = sourceExprs361 := by
  funext i
  fin_cases i <;> rfl

theorem node361_local (args : Fin 3 → ℕ) :
    node361.evaluate (fun r => eval args (table r)) = eval args node361.meaning := by
  change eval (fun i => eval args (table (node361.sources i))) node361.formula = _
  have h : (fun i => eval args (table (node361.sources i))) =
      (fun i => eval args (sourceExprs361 i)) := by
    funext i
    rw [congrFun node361_sources i]
  rw [h]
  exact node361_value args

theorem node362_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs362 i)) node362.formula =
      eval args node362.meaning := by
  intro args
  rfl

theorem node362_sources :
    (fun i => table (node362.sources i)) = sourceExprs362 := by
  funext i
  fin_cases i <;> rfl

theorem node362_local (args : Fin 3 → ℕ) :
    node362.evaluate (fun r => eval args (table r)) = eval args node362.meaning := by
  change eval (fun i => eval args (table (node362.sources i))) node362.formula = _
  have h : (fun i => eval args (table (node362.sources i))) =
      (fun i => eval args (sourceExprs362 i)) := by
    funext i
    rw [congrFun node362_sources i]
  rw [h]
  exact node362_value args

end SchurFormal.NativeSchedule.Circuit
