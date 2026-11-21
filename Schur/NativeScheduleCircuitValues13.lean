module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node393_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs393 i)) node393.formula =
      eval args node393.meaning := by
  intro args
  rfl

theorem node393_sources :
    (fun i => table (node393.sources i)) = sourceExprs393 := by
  funext i
  fin_cases i <;> rfl

theorem node393_local (args : Fin 3 → ℕ) :
    node393.evaluate (fun r => eval args (table r)) = eval args node393.meaning := by
  change eval (fun i => eval args (table (node393.sources i))) node393.formula = _
  have h : (fun i => eval args (table (node393.sources i))) =
      (fun i => eval args (sourceExprs393 i)) := by
    funext i
    rw [congrFun node393_sources i]
  rw [h]
  exact node393_value args

theorem node394_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs394 i)) node394.formula =
      eval args node394.meaning := by
  intro args
  rfl

theorem node394_sources :
    (fun i => table (node394.sources i)) = sourceExprs394 := by
  funext i
  fin_cases i <;> rfl

theorem node394_local (args : Fin 3 → ℕ) :
    node394.evaluate (fun r => eval args (table r)) = eval args node394.meaning := by
  change eval (fun i => eval args (table (node394.sources i))) node394.formula = _
  have h : (fun i => eval args (table (node394.sources i))) =
      (fun i => eval args (sourceExprs394 i)) := by
    funext i
    rw [congrFun node394_sources i]
  rw [h]
  exact node394_value args

theorem node395_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs395 i)) node395.formula =
      eval args node395.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning392 ≤ eval args meaning393 then 1 else 0 : ℕ) then eval args meaning389 else eval args meaning92) = (if eval args meaning392 ≤ eval args meaning393 then eval args meaning389 else eval args meaning92)
  exact select_flag_value _ _ _ _

theorem node395_sources :
    (fun i => table (node395.sources i)) = sourceExprs395 := by
  funext i
  fin_cases i <;> rfl

theorem node395_local (args : Fin 3 → ℕ) :
    node395.evaluate (fun r => eval args (table r)) = eval args node395.meaning := by
  change eval (fun i => eval args (table (node395.sources i))) node395.formula = _
  have h : (fun i => eval args (table (node395.sources i))) =
      (fun i => eval args (sourceExprs395 i)) := by
    funext i
    rw [congrFun node395_sources i]
  rw [h]
  exact node395_value args

theorem node396_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs396 i)) node396.formula =
      eval args node396.meaning := by
  intro args
  rfl

theorem node396_sources :
    (fun i => table (node396.sources i)) = sourceExprs396 := by
  funext i
  fin_cases i <;> rfl

theorem node396_local (args : Fin 3 → ℕ) :
    node396.evaluate (fun r => eval args (table r)) = eval args node396.meaning := by
  change eval (fun i => eval args (table (node396.sources i))) node396.formula = _
  have h : (fun i => eval args (table (node396.sources i))) =
      (fun i => eval args (sourceExprs396 i)) := by
    funext i
    rw [congrFun node396_sources i]
  rw [h]
  exact node396_value args

theorem node397_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs397 i)) node397.formula =
      eval args node397.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning392 ≤ eval args meaning393 then 1 else 0 : ℕ) then eval args meaning391 else eval args meaning91) = (if eval args meaning392 ≤ eval args meaning393 then eval args meaning391 else eval args meaning91)
  exact select_flag_value _ _ _ _

theorem node397_sources :
    (fun i => table (node397.sources i)) = sourceExprs397 := by
  funext i
  fin_cases i <;> rfl

theorem node397_local (args : Fin 3 → ℕ) :
    node397.evaluate (fun r => eval args (table r)) = eval args node397.meaning := by
  change eval (fun i => eval args (table (node397.sources i))) node397.formula = _
  have h : (fun i => eval args (table (node397.sources i))) =
      (fun i => eval args (sourceExprs397 i)) := by
    funext i
    rw [congrFun node397_sources i]
  rw [h]
  exact node397_value args

theorem node398_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs398 i)) node398.formula =
      eval args node398.meaning := by
  intro args
  rfl

theorem node398_sources :
    (fun i => table (node398.sources i)) = sourceExprs398 := by
  funext i
  fin_cases i <;> rfl

theorem node398_local (args : Fin 3 → ℕ) :
    node398.evaluate (fun r => eval args (table r)) = eval args node398.meaning := by
  change eval (fun i => eval args (table (node398.sources i))) node398.formula = _
  have h : (fun i => eval args (table (node398.sources i))) =
      (fun i => eval args (sourceExprs398 i)) := by
    funext i
    rw [congrFun node398_sources i]
  rw [h]
  exact node398_value args

theorem node399_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs399 i)) node399.formula =
      eval args node399.meaning := by
  intro args
  rfl

theorem node399_sources :
    (fun i => table (node399.sources i)) = sourceExprs399 := by
  funext i
  fin_cases i <;> rfl

theorem node399_local (args : Fin 3 → ℕ) :
    node399.evaluate (fun r => eval args (table r)) = eval args node399.meaning := by
  change eval (fun i => eval args (table (node399.sources i))) node399.formula = _
  have h : (fun i => eval args (table (node399.sources i))) =
      (fun i => eval args (sourceExprs399 i)) := by
    funext i
    rw [congrFun node399_sources i]
  rw [h]
  exact node399_value args

theorem node400_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs400 i)) node400.formula =
      eval args node400.meaning := by
  intro args
  rfl

theorem node400_sources :
    (fun i => table (node400.sources i)) = sourceExprs400 := by
  funext i
  fin_cases i <;> rfl

theorem node400_local (args : Fin 3 → ℕ) :
    node400.evaluate (fun r => eval args (table r)) = eval args node400.meaning := by
  change eval (fun i => eval args (table (node400.sources i))) node400.formula = _
  have h : (fun i => eval args (table (node400.sources i))) =
      (fun i => eval args (sourceExprs400 i)) := by
    funext i
    rw [congrFun node400_sources i]
  rw [h]
  exact node400_value args

theorem node401_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs401 i)) node401.formula =
      eval args node401.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning398 ≤ eval args meaning399 then 1 else 0 : ℕ) then eval args meaning395 else eval args meaning77) = (if eval args meaning398 ≤ eval args meaning399 then eval args meaning395 else eval args meaning77)
  exact select_flag_value _ _ _ _

theorem node401_sources :
    (fun i => table (node401.sources i)) = sourceExprs401 := by
  funext i
  fin_cases i <;> rfl

theorem node401_local (args : Fin 3 → ℕ) :
    node401.evaluate (fun r => eval args (table r)) = eval args node401.meaning := by
  change eval (fun i => eval args (table (node401.sources i))) node401.formula = _
  have h : (fun i => eval args (table (node401.sources i))) =
      (fun i => eval args (sourceExprs401 i)) := by
    funext i
    rw [congrFun node401_sources i]
  rw [h]
  exact node401_value args

theorem node402_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs402 i)) node402.formula =
      eval args node402.meaning := by
  intro args
  rfl

theorem node402_sources :
    (fun i => table (node402.sources i)) = sourceExprs402 := by
  funext i
  fin_cases i <;> rfl

theorem node402_local (args : Fin 3 → ℕ) :
    node402.evaluate (fun r => eval args (table r)) = eval args node402.meaning := by
  change eval (fun i => eval args (table (node402.sources i))) node402.formula = _
  have h : (fun i => eval args (table (node402.sources i))) =
      (fun i => eval args (sourceExprs402 i)) := by
    funext i
    rw [congrFun node402_sources i]
  rw [h]
  exact node402_value args

theorem node403_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs403 i)) node403.formula =
      eval args node403.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning398 ≤ eval args meaning399 then 1 else 0 : ℕ) then eval args meaning397 else eval args meaning75) = (if eval args meaning398 ≤ eval args meaning399 then eval args meaning397 else eval args meaning75)
  exact select_flag_value _ _ _ _

theorem node403_sources :
    (fun i => table (node403.sources i)) = sourceExprs403 := by
  funext i
  fin_cases i <;> rfl

theorem node403_local (args : Fin 3 → ℕ) :
    node403.evaluate (fun r => eval args (table r)) = eval args node403.meaning := by
  change eval (fun i => eval args (table (node403.sources i))) node403.formula = _
  have h : (fun i => eval args (table (node403.sources i))) =
      (fun i => eval args (sourceExprs403 i)) := by
    funext i
    rw [congrFun node403_sources i]
  rw [h]
  exact node403_value args

theorem node404_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs404 i)) node404.formula =
      eval args node404.meaning := by
  intro args
  rfl

theorem node404_sources :
    (fun i => table (node404.sources i)) = sourceExprs404 := by
  funext i
  fin_cases i <;> rfl

theorem node404_local (args : Fin 3 → ℕ) :
    node404.evaluate (fun r => eval args (table r)) = eval args node404.meaning := by
  change eval (fun i => eval args (table (node404.sources i))) node404.formula = _
  have h : (fun i => eval args (table (node404.sources i))) =
      (fun i => eval args (sourceExprs404 i)) := by
    funext i
    rw [congrFun node404_sources i]
  rw [h]
  exact node404_value args

theorem node405_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs405 i)) node405.formula =
      eval args node405.meaning := by
  intro args
  rfl

theorem node405_sources :
    (fun i => table (node405.sources i)) = sourceExprs405 := by
  funext i
  fin_cases i <;> rfl

theorem node405_local (args : Fin 3 → ℕ) :
    node405.evaluate (fun r => eval args (table r)) = eval args node405.meaning := by
  change eval (fun i => eval args (table (node405.sources i))) node405.formula = _
  have h : (fun i => eval args (table (node405.sources i))) =
      (fun i => eval args (sourceExprs405 i)) := by
    funext i
    rw [congrFun node405_sources i]
  rw [h]
  exact node405_value args

theorem node406_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs406 i)) node406.formula =
      eval args node406.meaning := by
  intro args
  rfl

theorem node406_sources :
    (fun i => table (node406.sources i)) = sourceExprs406 := by
  funext i
  fin_cases i <;> rfl

theorem node406_local (args : Fin 3 → ℕ) :
    node406.evaluate (fun r => eval args (table r)) = eval args node406.meaning := by
  change eval (fun i => eval args (table (node406.sources i))) node406.formula = _
  have h : (fun i => eval args (table (node406.sources i))) =
      (fun i => eval args (sourceExprs406 i)) := by
    funext i
    rw [congrFun node406_sources i]
  rw [h]
  exact node406_value args

theorem node407_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs407 i)) node407.formula =
      eval args node407.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning404 ≤ eval args meaning405 then 1 else 0 : ℕ) then eval args meaning401 else eval args meaning20) = (if eval args meaning404 ≤ eval args meaning405 then eval args meaning401 else eval args meaning20)
  exact select_flag_value _ _ _ _

theorem node407_sources :
    (fun i => table (node407.sources i)) = sourceExprs407 := by
  funext i
  fin_cases i <;> rfl

theorem node407_local (args : Fin 3 → ℕ) :
    node407.evaluate (fun r => eval args (table r)) = eval args node407.meaning := by
  change eval (fun i => eval args (table (node407.sources i))) node407.formula = _
  have h : (fun i => eval args (table (node407.sources i))) =
      (fun i => eval args (sourceExprs407 i)) := by
    funext i
    rw [congrFun node407_sources i]
  rw [h]
  exact node407_value args

theorem node408_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs408 i)) node408.formula =
      eval args node408.meaning := by
  intro args
  rfl

theorem node408_sources :
    (fun i => table (node408.sources i)) = sourceExprs408 := by
  funext i
  fin_cases i <;> rfl

theorem node408_local (args : Fin 3 → ℕ) :
    node408.evaluate (fun r => eval args (table r)) = eval args node408.meaning := by
  change eval (fun i => eval args (table (node408.sources i))) node408.formula = _
  have h : (fun i => eval args (table (node408.sources i))) =
      (fun i => eval args (sourceExprs408 i)) := by
    funext i
    rw [congrFun node408_sources i]
  rw [h]
  exact node408_value args

theorem node409_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs409 i)) node409.formula =
      eval args node409.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning404 ≤ eval args meaning405 then 1 else 0 : ℕ) then eval args meaning403 else eval args meaning7) = (if eval args meaning404 ≤ eval args meaning405 then eval args meaning403 else eval args meaning7)
  exact select_flag_value _ _ _ _

theorem node409_sources :
    (fun i => table (node409.sources i)) = sourceExprs409 := by
  funext i
  fin_cases i <;> rfl

theorem node409_local (args : Fin 3 → ℕ) :
    node409.evaluate (fun r => eval args (table r)) = eval args node409.meaning := by
  change eval (fun i => eval args (table (node409.sources i))) node409.formula = _
  have h : (fun i => eval args (table (node409.sources i))) =
      (fun i => eval args (sourceExprs409 i)) := by
    funext i
    rw [congrFun node409_sources i]
  rw [h]
  exact node409_value args

theorem node410_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs410 i)) node410.formula =
      eval args node410.meaning := by
  intro args
  rfl

theorem node410_sources :
    (fun i => table (node410.sources i)) = sourceExprs410 := by
  funext i
  fin_cases i <;> rfl

theorem node410_local (args : Fin 3 → ℕ) :
    node410.evaluate (fun r => eval args (table r)) = eval args node410.meaning := by
  change eval (fun i => eval args (table (node410.sources i))) node410.formula = _
  have h : (fun i => eval args (table (node410.sources i))) =
      (fun i => eval args (sourceExprs410 i)) := by
    funext i
    rw [congrFun node410_sources i]
  rw [h]
  exact node410_value args

theorem node411_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs411 i)) node411.formula =
      eval args node411.meaning := by
  intro args
  rfl

theorem node411_sources :
    (fun i => table (node411.sources i)) = sourceExprs411 := by
  funext i
  fin_cases i <;> rfl

theorem node411_local (args : Fin 3 → ℕ) :
    node411.evaluate (fun r => eval args (table r)) = eval args node411.meaning := by
  change eval (fun i => eval args (table (node411.sources i))) node411.formula = _
  have h : (fun i => eval args (table (node411.sources i))) =
      (fun i => eval args (sourceExprs411 i)) := by
    funext i
    rw [congrFun node411_sources i]
  rw [h]
  exact node411_value args

theorem node412_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs412 i)) node412.formula =
      eval args node412.meaning := by
  intro args
  rfl

theorem node412_sources :
    (fun i => table (node412.sources i)) = sourceExprs412 := by
  funext i
  fin_cases i <;> rfl

theorem node412_local (args : Fin 3 → ℕ) :
    node412.evaluate (fun r => eval args (table r)) = eval args node412.meaning := by
  change eval (fun i => eval args (table (node412.sources i))) node412.formula = _
  have h : (fun i => eval args (table (node412.sources i))) =
      (fun i => eval args (sourceExprs412 i)) := by
    funext i
    rw [congrFun node412_sources i]
  rw [h]
  exact node412_value args

theorem node413_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs413 i)) node413.formula =
      eval args node413.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning410 ≤ eval args meaning411 then 1 else 0 : ℕ) then eval args meaning407 else eval args meaning192) = (if eval args meaning410 ≤ eval args meaning411 then eval args meaning407 else eval args meaning192)
  exact select_flag_value _ _ _ _

theorem node413_sources :
    (fun i => table (node413.sources i)) = sourceExprs413 := by
  funext i
  fin_cases i <;> rfl

theorem node413_local (args : Fin 3 → ℕ) :
    node413.evaluate (fun r => eval args (table r)) = eval args node413.meaning := by
  change eval (fun i => eval args (table (node413.sources i))) node413.formula = _
  have h : (fun i => eval args (table (node413.sources i))) =
      (fun i => eval args (sourceExprs413 i)) := by
    funext i
    rw [congrFun node413_sources i]
  rw [h]
  exact node413_value args

theorem node414_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs414 i)) node414.formula =
      eval args node414.meaning := by
  intro args
  rfl

theorem node414_sources :
    (fun i => table (node414.sources i)) = sourceExprs414 := by
  funext i
  fin_cases i <;> rfl

theorem node414_local (args : Fin 3 → ℕ) :
    node414.evaluate (fun r => eval args (table r)) = eval args node414.meaning := by
  change eval (fun i => eval args (table (node414.sources i))) node414.formula = _
  have h : (fun i => eval args (table (node414.sources i))) =
      (fun i => eval args (sourceExprs414 i)) := by
    funext i
    rw [congrFun node414_sources i]
  rw [h]
  exact node414_value args

theorem node415_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs415 i)) node415.formula =
      eval args node415.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning410 ≤ eval args meaning411 then 1 else 0 : ℕ) then eval args meaning409 else eval args meaning193) = (if eval args meaning410 ≤ eval args meaning411 then eval args meaning409 else eval args meaning193)
  exact select_flag_value _ _ _ _

theorem node415_sources :
    (fun i => table (node415.sources i)) = sourceExprs415 := by
  funext i
  fin_cases i <;> rfl

theorem node415_local (args : Fin 3 → ℕ) :
    node415.evaluate (fun r => eval args (table r)) = eval args node415.meaning := by
  change eval (fun i => eval args (table (node415.sources i))) node415.formula = _
  have h : (fun i => eval args (table (node415.sources i))) =
      (fun i => eval args (sourceExprs415 i)) := by
    funext i
    rw [congrFun node415_sources i]
  rw [h]
  exact node415_value args

theorem node416_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs416 i)) node416.formula =
      eval args node416.meaning := by
  intro args
  rfl

theorem node416_sources :
    (fun i => table (node416.sources i)) = sourceExprs416 := by
  funext i
  fin_cases i <;> rfl

theorem node416_local (args : Fin 3 → ℕ) :
    node416.evaluate (fun r => eval args (table r)) = eval args node416.meaning := by
  change eval (fun i => eval args (table (node416.sources i))) node416.formula = _
  have h : (fun i => eval args (table (node416.sources i))) =
      (fun i => eval args (sourceExprs416 i)) := by
    funext i
    rw [congrFun node416_sources i]
  rw [h]
  exact node416_value args

theorem node417_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs417 i)) node417.formula =
      eval args node417.meaning := by
  intro args
  rfl

theorem node417_sources :
    (fun i => table (node417.sources i)) = sourceExprs417 := by
  funext i
  fin_cases i <;> rfl

theorem node417_local (args : Fin 3 → ℕ) :
    node417.evaluate (fun r => eval args (table r)) = eval args node417.meaning := by
  change eval (fun i => eval args (table (node417.sources i))) node417.formula = _
  have h : (fun i => eval args (table (node417.sources i))) =
      (fun i => eval args (sourceExprs417 i)) := by
    funext i
    rw [congrFun node417_sources i]
  rw [h]
  exact node417_value args

theorem node418_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs418 i)) node418.formula =
      eval args node418.meaning := by
  intro args
  rfl

theorem node418_sources :
    (fun i => table (node418.sources i)) = sourceExprs418 := by
  funext i
  fin_cases i <;> rfl

theorem node418_local (args : Fin 3 → ℕ) :
    node418.evaluate (fun r => eval args (table r)) = eval args node418.meaning := by
  change eval (fun i => eval args (table (node418.sources i))) node418.formula = _
  have h : (fun i => eval args (table (node418.sources i))) =
      (fun i => eval args (sourceExprs418 i)) := by
    funext i
    rw [congrFun node418_sources i]
  rw [h]
  exact node418_value args

theorem node419_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs419 i)) node419.formula =
      eval args node419.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning416 ≤ eval args meaning417 then 1 else 0 : ℕ) then eval args meaning413 else eval args meaning86) = (if eval args meaning416 ≤ eval args meaning417 then eval args meaning413 else eval args meaning86)
  exact select_flag_value _ _ _ _

theorem node419_sources :
    (fun i => table (node419.sources i)) = sourceExprs419 := by
  funext i
  fin_cases i <;> rfl

theorem node419_local (args : Fin 3 → ℕ) :
    node419.evaluate (fun r => eval args (table r)) = eval args node419.meaning := by
  change eval (fun i => eval args (table (node419.sources i))) node419.formula = _
  have h : (fun i => eval args (table (node419.sources i))) =
      (fun i => eval args (sourceExprs419 i)) := by
    funext i
    rw [congrFun node419_sources i]
  rw [h]
  exact node419_value args

theorem node420_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs420 i)) node420.formula =
      eval args node420.meaning := by
  intro args
  rfl

theorem node420_sources :
    (fun i => table (node420.sources i)) = sourceExprs420 := by
  funext i
  fin_cases i <;> rfl

theorem node420_local (args : Fin 3 → ℕ) :
    node420.evaluate (fun r => eval args (table r)) = eval args node420.meaning := by
  change eval (fun i => eval args (table (node420.sources i))) node420.formula = _
  have h : (fun i => eval args (table (node420.sources i))) =
      (fun i => eval args (sourceExprs420 i)) := by
    funext i
    rw [congrFun node420_sources i]
  rw [h]
  exact node420_value args

theorem node421_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs421 i)) node421.formula =
      eval args node421.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning416 ≤ eval args meaning417 then 1 else 0 : ℕ) then eval args meaning415 else eval args meaning87) = (if eval args meaning416 ≤ eval args meaning417 then eval args meaning415 else eval args meaning87)
  exact select_flag_value _ _ _ _

theorem node421_sources :
    (fun i => table (node421.sources i)) = sourceExprs421 := by
  funext i
  fin_cases i <;> rfl

theorem node421_local (args : Fin 3 → ℕ) :
    node421.evaluate (fun r => eval args (table r)) = eval args node421.meaning := by
  change eval (fun i => eval args (table (node421.sources i))) node421.formula = _
  have h : (fun i => eval args (table (node421.sources i))) =
      (fun i => eval args (sourceExprs421 i)) := by
    funext i
    rw [congrFun node421_sources i]
  rw [h]
  exact node421_value args

theorem node422_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs422 i)) node422.formula =
      eval args node422.meaning := by
  intro args
  rfl

theorem node422_sources :
    (fun i => table (node422.sources i)) = sourceExprs422 := by
  funext i
  fin_cases i <;> rfl

theorem node422_local (args : Fin 3 → ℕ) :
    node422.evaluate (fun r => eval args (table r)) = eval args node422.meaning := by
  change eval (fun i => eval args (table (node422.sources i))) node422.formula = _
  have h : (fun i => eval args (table (node422.sources i))) =
      (fun i => eval args (sourceExprs422 i)) := by
    funext i
    rw [congrFun node422_sources i]
  rw [h]
  exact node422_value args

end SchurFormal.NativeSchedule.Circuit
