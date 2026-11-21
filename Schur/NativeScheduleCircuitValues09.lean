module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node273_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs273 i)) node273.formula =
      eval args node273.meaning := by
  intro args
  rfl

theorem node273_sources :
    (fun i => table (node273.sources i)) = sourceExprs273 := by
  funext i
  fin_cases i <;> rfl

theorem node273_local (args : Fin 3 → ℕ) :
    node273.evaluate (fun r => eval args (table r)) = eval args node273.meaning := by
  change eval (fun i => eval args (table (node273.sources i))) node273.formula = _
  have h : (fun i => eval args (table (node273.sources i))) =
      (fun i => eval args (sourceExprs273 i)) := by
    funext i
    rw [congrFun node273_sources i]
  rw [h]
  exact node273_value args

theorem node274_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs274 i)) node274.formula =
      eval args node274.meaning := by
  intro args
  rfl

theorem node274_sources :
    (fun i => table (node274.sources i)) = sourceExprs274 := by
  funext i
  fin_cases i <;> rfl

theorem node274_local (args : Fin 3 → ℕ) :
    node274.evaluate (fun r => eval args (table r)) = eval args node274.meaning := by
  change eval (fun i => eval args (table (node274.sources i))) node274.formula = _
  have h : (fun i => eval args (table (node274.sources i))) =
      (fun i => eval args (sourceExprs274 i)) := by
    funext i
    rw [congrFun node274_sources i]
  rw [h]
  exact node274_value args

theorem node275_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs275 i)) node275.formula =
      eval args node275.meaning := by
  intro args
  rfl

theorem node275_sources :
    (fun i => table (node275.sources i)) = sourceExprs275 := by
  funext i
  fin_cases i <;> rfl

theorem node275_local (args : Fin 3 → ℕ) :
    node275.evaluate (fun r => eval args (table r)) = eval args node275.meaning := by
  change eval (fun i => eval args (table (node275.sources i))) node275.formula = _
  have h : (fun i => eval args (table (node275.sources i))) =
      (fun i => eval args (sourceExprs275 i)) := by
    funext i
    rw [congrFun node275_sources i]
  rw [h]
  exact node275_value args

theorem node276_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs276 i)) node276.formula =
      eval args node276.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning273 ≤ eval args meaning274 then 1 else 0 : ℕ) then eval args meaning240 else eval args meaning270) = (if eval args meaning273 ≤ eval args meaning274 then eval args meaning240 else eval args meaning270)
  exact select_flag_value _ _ _ _

theorem node276_sources :
    (fun i => table (node276.sources i)) = sourceExprs276 := by
  funext i
  fin_cases i <;> rfl

theorem node276_local (args : Fin 3 → ℕ) :
    node276.evaluate (fun r => eval args (table r)) = eval args node276.meaning := by
  change eval (fun i => eval args (table (node276.sources i))) node276.formula = _
  have h : (fun i => eval args (table (node276.sources i))) =
      (fun i => eval args (sourceExprs276 i)) := by
    funext i
    rw [congrFun node276_sources i]
  rw [h]
  exact node276_value args

theorem node277_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs277 i)) node277.formula =
      eval args node277.meaning := by
  intro args
  rfl

theorem node277_sources :
    (fun i => table (node277.sources i)) = sourceExprs277 := by
  funext i
  fin_cases i <;> rfl

theorem node277_local (args : Fin 3 → ℕ) :
    node277.evaluate (fun r => eval args (table r)) = eval args node277.meaning := by
  change eval (fun i => eval args (table (node277.sources i))) node277.formula = _
  have h : (fun i => eval args (table (node277.sources i))) =
      (fun i => eval args (sourceExprs277 i)) := by
    funext i
    rw [congrFun node277_sources i]
  rw [h]
  exact node277_value args

theorem node278_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs278 i)) node278.formula =
      eval args node278.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning273 ≤ eval args meaning274 then 1 else 0 : ℕ) then eval args meaning241 else eval args meaning272) = (if eval args meaning273 ≤ eval args meaning274 then eval args meaning241 else eval args meaning272)
  exact select_flag_value _ _ _ _

theorem node278_sources :
    (fun i => table (node278.sources i)) = sourceExprs278 := by
  funext i
  fin_cases i <;> rfl

theorem node278_local (args : Fin 3 → ℕ) :
    node278.evaluate (fun r => eval args (table r)) = eval args node278.meaning := by
  change eval (fun i => eval args (table (node278.sources i))) node278.formula = _
  have h : (fun i => eval args (table (node278.sources i))) =
      (fun i => eval args (sourceExprs278 i)) := by
    funext i
    rw [congrFun node278_sources i]
  rw [h]
  exact node278_value args

theorem node279_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs279 i)) node279.formula =
      eval args node279.meaning := by
  intro args
  rfl

theorem node279_sources :
    (fun i => table (node279.sources i)) = sourceExprs279 := by
  funext i
  fin_cases i <;> rfl

theorem node279_local (args : Fin 3 → ℕ) :
    node279.evaluate (fun r => eval args (table r)) = eval args node279.meaning := by
  change eval (fun i => eval args (table (node279.sources i))) node279.formula = _
  have h : (fun i => eval args (table (node279.sources i))) =
      (fun i => eval args (sourceExprs279 i)) := by
    funext i
    rw [congrFun node279_sources i]
  rw [h]
  exact node279_value args

theorem node280_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs280 i)) node280.formula =
      eval args node280.meaning := by
  intro args
  rfl

theorem node280_sources :
    (fun i => table (node280.sources i)) = sourceExprs280 := by
  funext i
  fin_cases i <;> rfl

theorem node280_local (args : Fin 3 → ℕ) :
    node280.evaluate (fun r => eval args (table r)) = eval args node280.meaning := by
  change eval (fun i => eval args (table (node280.sources i))) node280.formula = _
  have h : (fun i => eval args (table (node280.sources i))) =
      (fun i => eval args (sourceExprs280 i)) := by
    funext i
    rw [congrFun node280_sources i]
  rw [h]
  exact node280_value args

theorem node281_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs281 i)) node281.formula =
      eval args node281.meaning := by
  intro args
  rfl

theorem node281_sources :
    (fun i => table (node281.sources i)) = sourceExprs281 := by
  funext i
  fin_cases i <;> rfl

theorem node281_local (args : Fin 3 → ℕ) :
    node281.evaluate (fun r => eval args (table r)) = eval args node281.meaning := by
  change eval (fun i => eval args (table (node281.sources i))) node281.formula = _
  have h : (fun i => eval args (table (node281.sources i))) =
      (fun i => eval args (sourceExprs281 i)) := by
    funext i
    rw [congrFun node281_sources i]
  rw [h]
  exact node281_value args

theorem node282_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs282 i)) node282.formula =
      eval args node282.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning279 ≤ eval args meaning280 then 1 else 0 : ℕ) then eval args meaning232 else eval args meaning276) = (if eval args meaning279 ≤ eval args meaning280 then eval args meaning232 else eval args meaning276)
  exact select_flag_value _ _ _ _

theorem node282_sources :
    (fun i => table (node282.sources i)) = sourceExprs282 := by
  funext i
  fin_cases i <;> rfl

theorem node282_local (args : Fin 3 → ℕ) :
    node282.evaluate (fun r => eval args (table r)) = eval args node282.meaning := by
  change eval (fun i => eval args (table (node282.sources i))) node282.formula = _
  have h : (fun i => eval args (table (node282.sources i))) =
      (fun i => eval args (sourceExprs282 i)) := by
    funext i
    rw [congrFun node282_sources i]
  rw [h]
  exact node282_value args

theorem node283_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs283 i)) node283.formula =
      eval args node283.meaning := by
  intro args
  rfl

theorem node283_sources :
    (fun i => table (node283.sources i)) = sourceExprs283 := by
  funext i
  fin_cases i <;> rfl

theorem node283_local (args : Fin 3 → ℕ) :
    node283.evaluate (fun r => eval args (table r)) = eval args node283.meaning := by
  change eval (fun i => eval args (table (node283.sources i))) node283.formula = _
  have h : (fun i => eval args (table (node283.sources i))) =
      (fun i => eval args (sourceExprs283 i)) := by
    funext i
    rw [congrFun node283_sources i]
  rw [h]
  exact node283_value args

theorem node284_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs284 i)) node284.formula =
      eval args node284.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning279 ≤ eval args meaning280 then 1 else 0 : ℕ) then eval args meaning233 else eval args meaning278) = (if eval args meaning279 ≤ eval args meaning280 then eval args meaning233 else eval args meaning278)
  exact select_flag_value _ _ _ _

theorem node284_sources :
    (fun i => table (node284.sources i)) = sourceExprs284 := by
  funext i
  fin_cases i <;> rfl

theorem node284_local (args : Fin 3 → ℕ) :
    node284.evaluate (fun r => eval args (table r)) = eval args node284.meaning := by
  change eval (fun i => eval args (table (node284.sources i))) node284.formula = _
  have h : (fun i => eval args (table (node284.sources i))) =
      (fun i => eval args (sourceExprs284 i)) := by
    funext i
    rw [congrFun node284_sources i]
  rw [h]
  exact node284_value args

theorem node285_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs285 i)) node285.formula =
      eval args node285.meaning := by
  intro args
  rfl

theorem node285_sources :
    (fun i => table (node285.sources i)) = sourceExprs285 := by
  funext i
  fin_cases i <;> rfl

theorem node285_local (args : Fin 3 → ℕ) :
    node285.evaluate (fun r => eval args (table r)) = eval args node285.meaning := by
  change eval (fun i => eval args (table (node285.sources i))) node285.formula = _
  have h : (fun i => eval args (table (node285.sources i))) =
      (fun i => eval args (sourceExprs285 i)) := by
    funext i
    rw [congrFun node285_sources i]
  rw [h]
  exact node285_value args

theorem node286_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs286 i)) node286.formula =
      eval args node286.meaning := by
  intro args
  rfl

theorem node286_sources :
    (fun i => table (node286.sources i)) = sourceExprs286 := by
  funext i
  fin_cases i <;> rfl

theorem node286_local (args : Fin 3 → ℕ) :
    node286.evaluate (fun r => eval args (table r)) = eval args node286.meaning := by
  change eval (fun i => eval args (table (node286.sources i))) node286.formula = _
  have h : (fun i => eval args (table (node286.sources i))) =
      (fun i => eval args (sourceExprs286 i)) := by
    funext i
    rw [congrFun node286_sources i]
  rw [h]
  exact node286_value args

theorem node287_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs287 i)) node287.formula =
      eval args node287.meaning := by
  intro args
  rfl

theorem node287_sources :
    (fun i => table (node287.sources i)) = sourceExprs287 := by
  funext i
  fin_cases i <;> rfl

theorem node287_local (args : Fin 3 → ℕ) :
    node287.evaluate (fun r => eval args (table r)) = eval args node287.meaning := by
  change eval (fun i => eval args (table (node287.sources i))) node287.formula = _
  have h : (fun i => eval args (table (node287.sources i))) =
      (fun i => eval args (sourceExprs287 i)) := by
    funext i
    rw [congrFun node287_sources i]
  rw [h]
  exact node287_value args

theorem node288_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs288 i)) node288.formula =
      eval args node288.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning285 ≤ eval args meaning286 then 1 else 0 : ℕ) then eval args meaning225 else eval args meaning282) = (if eval args meaning285 ≤ eval args meaning286 then eval args meaning225 else eval args meaning282)
  exact select_flag_value _ _ _ _

theorem node288_sources :
    (fun i => table (node288.sources i)) = sourceExprs288 := by
  funext i
  fin_cases i <;> rfl

theorem node288_local (args : Fin 3 → ℕ) :
    node288.evaluate (fun r => eval args (table r)) = eval args node288.meaning := by
  change eval (fun i => eval args (table (node288.sources i))) node288.formula = _
  have h : (fun i => eval args (table (node288.sources i))) =
      (fun i => eval args (sourceExprs288 i)) := by
    funext i
    rw [congrFun node288_sources i]
  rw [h]
  exact node288_value args

theorem node289_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs289 i)) node289.formula =
      eval args node289.meaning := by
  intro args
  rfl

theorem node289_sources :
    (fun i => table (node289.sources i)) = sourceExprs289 := by
  funext i
  fin_cases i <;> rfl

theorem node289_local (args : Fin 3 → ℕ) :
    node289.evaluate (fun r => eval args (table r)) = eval args node289.meaning := by
  change eval (fun i => eval args (table (node289.sources i))) node289.formula = _
  have h : (fun i => eval args (table (node289.sources i))) =
      (fun i => eval args (sourceExprs289 i)) := by
    funext i
    rw [congrFun node289_sources i]
  rw [h]
  exact node289_value args

theorem node290_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs290 i)) node290.formula =
      eval args node290.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning285 ≤ eval args meaning286 then 1 else 0 : ℕ) then eval args meaning226 else eval args meaning284) = (if eval args meaning285 ≤ eval args meaning286 then eval args meaning226 else eval args meaning284)
  exact select_flag_value _ _ _ _

theorem node290_sources :
    (fun i => table (node290.sources i)) = sourceExprs290 := by
  funext i
  fin_cases i <;> rfl

theorem node290_local (args : Fin 3 → ℕ) :
    node290.evaluate (fun r => eval args (table r)) = eval args node290.meaning := by
  change eval (fun i => eval args (table (node290.sources i))) node290.formula = _
  have h : (fun i => eval args (table (node290.sources i))) =
      (fun i => eval args (sourceExprs290 i)) := by
    funext i
    rw [congrFun node290_sources i]
  rw [h]
  exact node290_value args

theorem node291_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs291 i)) node291.formula =
      eval args node291.meaning := by
  intro args
  rfl

theorem node291_sources :
    (fun i => table (node291.sources i)) = sourceExprs291 := by
  funext i
  fin_cases i <;> rfl

theorem node291_local (args : Fin 3 → ℕ) :
    node291.evaluate (fun r => eval args (table r)) = eval args node291.meaning := by
  change eval (fun i => eval args (table (node291.sources i))) node291.formula = _
  have h : (fun i => eval args (table (node291.sources i))) =
      (fun i => eval args (sourceExprs291 i)) := by
    funext i
    rw [congrFun node291_sources i]
  rw [h]
  exact node291_value args

theorem node292_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs292 i)) node292.formula =
      eval args node292.meaning := by
  intro args
  rfl

theorem node292_sources :
    (fun i => table (node292.sources i)) = sourceExprs292 := by
  funext i
  fin_cases i <;> rfl

theorem node292_local (args : Fin 3 → ℕ) :
    node292.evaluate (fun r => eval args (table r)) = eval args node292.meaning := by
  change eval (fun i => eval args (table (node292.sources i))) node292.formula = _
  have h : (fun i => eval args (table (node292.sources i))) =
      (fun i => eval args (sourceExprs292 i)) := by
    funext i
    rw [congrFun node292_sources i]
  rw [h]
  exact node292_value args

theorem node293_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs293 i)) node293.formula =
      eval args node293.meaning := by
  intro args
  rfl

theorem node293_sources :
    (fun i => table (node293.sources i)) = sourceExprs293 := by
  funext i
  fin_cases i <;> rfl

theorem node293_local (args : Fin 3 → ℕ) :
    node293.evaluate (fun r => eval args (table r)) = eval args node293.meaning := by
  change eval (fun i => eval args (table (node293.sources i))) node293.formula = _
  have h : (fun i => eval args (table (node293.sources i))) =
      (fun i => eval args (sourceExprs293 i)) := by
    funext i
    rw [congrFun node293_sources i]
  rw [h]
  exact node293_value args

theorem node294_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs294 i)) node294.formula =
      eval args node294.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning291 ≤ eval args meaning292 then 1 else 0 : ℕ) then eval args meaning29 else eval args meaning288) = (if eval args meaning291 ≤ eval args meaning292 then eval args meaning29 else eval args meaning288)
  exact select_flag_value _ _ _ _

theorem node294_sources :
    (fun i => table (node294.sources i)) = sourceExprs294 := by
  funext i
  fin_cases i <;> rfl

theorem node294_local (args : Fin 3 → ℕ) :
    node294.evaluate (fun r => eval args (table r)) = eval args node294.meaning := by
  change eval (fun i => eval args (table (node294.sources i))) node294.formula = _
  have h : (fun i => eval args (table (node294.sources i))) =
      (fun i => eval args (sourceExprs294 i)) := by
    funext i
    rw [congrFun node294_sources i]
  rw [h]
  exact node294_value args

theorem node295_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs295 i)) node295.formula =
      eval args node295.meaning := by
  intro args
  rfl

theorem node295_sources :
    (fun i => table (node295.sources i)) = sourceExprs295 := by
  funext i
  fin_cases i <;> rfl

theorem node295_local (args : Fin 3 → ℕ) :
    node295.evaluate (fun r => eval args (table r)) = eval args node295.meaning := by
  change eval (fun i => eval args (table (node295.sources i))) node295.formula = _
  have h : (fun i => eval args (table (node295.sources i))) =
      (fun i => eval args (sourceExprs295 i)) := by
    funext i
    rw [congrFun node295_sources i]
  rw [h]
  exact node295_value args

theorem node296_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs296 i)) node296.formula =
      eval args node296.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning291 ≤ eval args meaning292 then 1 else 0 : ℕ) then eval args meaning222 else eval args meaning290) = (if eval args meaning291 ≤ eval args meaning292 then eval args meaning222 else eval args meaning290)
  exact select_flag_value _ _ _ _

theorem node296_sources :
    (fun i => table (node296.sources i)) = sourceExprs296 := by
  funext i
  fin_cases i <;> rfl

theorem node296_local (args : Fin 3 → ℕ) :
    node296.evaluate (fun r => eval args (table r)) = eval args node296.meaning := by
  change eval (fun i => eval args (table (node296.sources i))) node296.formula = _
  have h : (fun i => eval args (table (node296.sources i))) =
      (fun i => eval args (sourceExprs296 i)) := by
    funext i
    rw [congrFun node296_sources i]
  rw [h]
  exact node296_value args

theorem node297_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs297 i)) node297.formula =
      eval args node297.meaning := by
  intro args
  rfl

theorem node297_sources :
    (fun i => table (node297.sources i)) = sourceExprs297 := by
  funext i
  fin_cases i <;> rfl

theorem node297_local (args : Fin 3 → ℕ) :
    node297.evaluate (fun r => eval args (table r)) = eval args node297.meaning := by
  change eval (fun i => eval args (table (node297.sources i))) node297.formula = _
  have h : (fun i => eval args (table (node297.sources i))) =
      (fun i => eval args (sourceExprs297 i)) := by
    funext i
    rw [congrFun node297_sources i]
  rw [h]
  exact node297_value args

theorem node298_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs298 i)) node298.formula =
      eval args node298.meaning := by
  intro args
  rfl

theorem node298_sources :
    (fun i => table (node298.sources i)) = sourceExprs298 := by
  funext i
  fin_cases i <;> rfl

theorem node298_local (args : Fin 3 → ℕ) :
    node298.evaluate (fun r => eval args (table r)) = eval args node298.meaning := by
  change eval (fun i => eval args (table (node298.sources i))) node298.formula = _
  have h : (fun i => eval args (table (node298.sources i))) =
      (fun i => eval args (sourceExprs298 i)) := by
    funext i
    rw [congrFun node298_sources i]
  rw [h]
  exact node298_value args

theorem node299_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs299 i)) node299.formula =
      eval args node299.meaning := by
  intro args
  rfl

theorem node299_sources :
    (fun i => table (node299.sources i)) = sourceExprs299 := by
  funext i
  fin_cases i <;> rfl

theorem node299_local (args : Fin 3 → ℕ) :
    node299.evaluate (fun r => eval args (table r)) = eval args node299.meaning := by
  change eval (fun i => eval args (table (node299.sources i))) node299.formula = _
  have h : (fun i => eval args (table (node299.sources i))) =
      (fun i => eval args (sourceExprs299 i)) := by
    funext i
    rw [congrFun node299_sources i]
  rw [h]
  exact node299_value args

theorem node300_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs300 i)) node300.formula =
      eval args node300.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning297 ≤ eval args meaning298 then 1 else 0 : ℕ) then eval args meaning218 else eval args meaning294) = (if eval args meaning297 ≤ eval args meaning298 then eval args meaning218 else eval args meaning294)
  exact select_flag_value _ _ _ _

theorem node300_sources :
    (fun i => table (node300.sources i)) = sourceExprs300 := by
  funext i
  fin_cases i <;> rfl

theorem node300_local (args : Fin 3 → ℕ) :
    node300.evaluate (fun r => eval args (table r)) = eval args node300.meaning := by
  change eval (fun i => eval args (table (node300.sources i))) node300.formula = _
  have h : (fun i => eval args (table (node300.sources i))) =
      (fun i => eval args (sourceExprs300 i)) := by
    funext i
    rw [congrFun node300_sources i]
  rw [h]
  exact node300_value args

theorem node301_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs301 i)) node301.formula =
      eval args node301.meaning := by
  intro args
  rfl

theorem node301_sources :
    (fun i => table (node301.sources i)) = sourceExprs301 := by
  funext i
  fin_cases i <;> rfl

theorem node301_local (args : Fin 3 → ℕ) :
    node301.evaluate (fun r => eval args (table r)) = eval args node301.meaning := by
  change eval (fun i => eval args (table (node301.sources i))) node301.formula = _
  have h : (fun i => eval args (table (node301.sources i))) =
      (fun i => eval args (sourceExprs301 i)) := by
    funext i
    rw [congrFun node301_sources i]
  rw [h]
  exact node301_value args

theorem node302_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs302 i)) node302.formula =
      eval args node302.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning297 ≤ eval args meaning298 then 1 else 0 : ℕ) then eval args meaning219 else eval args meaning296) = (if eval args meaning297 ≤ eval args meaning298 then eval args meaning219 else eval args meaning296)
  exact select_flag_value _ _ _ _

theorem node302_sources :
    (fun i => table (node302.sources i)) = sourceExprs302 := by
  funext i
  fin_cases i <;> rfl

theorem node302_local (args : Fin 3 → ℕ) :
    node302.evaluate (fun r => eval args (table r)) = eval args node302.meaning := by
  change eval (fun i => eval args (table (node302.sources i))) node302.formula = _
  have h : (fun i => eval args (table (node302.sources i))) =
      (fun i => eval args (sourceExprs302 i)) := by
    funext i
    rw [congrFun node302_sources i]
  rw [h]
  exact node302_value args

end SchurFormal.NativeSchedule.Circuit
