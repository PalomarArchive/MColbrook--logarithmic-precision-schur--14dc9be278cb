module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node303_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs303 i)) node303.formula =
      eval args node303.meaning := by
  intro args
  rfl

theorem node303_sources :
    (fun i => table (node303.sources i)) = sourceExprs303 := by
  funext i
  fin_cases i <;> rfl

theorem node303_local (args : Fin 3 → ℕ) :
    node303.evaluate (fun r => eval args (table r)) = eval args node303.meaning := by
  change eval (fun i => eval args (table (node303.sources i))) node303.formula = _
  have h : (fun i => eval args (table (node303.sources i))) =
      (fun i => eval args (sourceExprs303 i)) := by
    funext i
    rw [congrFun node303_sources i]
  rw [h]
  exact node303_value args

theorem node304_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs304 i)) node304.formula =
      eval args node304.meaning := by
  intro args
  rfl

theorem node304_sources :
    (fun i => table (node304.sources i)) = sourceExprs304 := by
  funext i
  fin_cases i <;> rfl

theorem node304_local (args : Fin 3 → ℕ) :
    node304.evaluate (fun r => eval args (table r)) = eval args node304.meaning := by
  change eval (fun i => eval args (table (node304.sources i))) node304.formula = _
  have h : (fun i => eval args (table (node304.sources i))) =
      (fun i => eval args (sourceExprs304 i)) := by
    funext i
    rw [congrFun node304_sources i]
  rw [h]
  exact node304_value args

theorem node305_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs305 i)) node305.formula =
      eval args node305.meaning := by
  intro args
  rfl

theorem node305_sources :
    (fun i => table (node305.sources i)) = sourceExprs305 := by
  funext i
  fin_cases i <;> rfl

theorem node305_local (args : Fin 3 → ℕ) :
    node305.evaluate (fun r => eval args (table r)) = eval args node305.meaning := by
  change eval (fun i => eval args (table (node305.sources i))) node305.formula = _
  have h : (fun i => eval args (table (node305.sources i))) =
      (fun i => eval args (sourceExprs305 i)) := by
    funext i
    rw [congrFun node305_sources i]
  rw [h]
  exact node305_value args

theorem node306_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs306 i)) node306.formula =
      eval args node306.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning303 ≤ eval args meaning304 then 1 else 0 : ℕ) then eval args meaning214 else eval args meaning300) = (if eval args meaning303 ≤ eval args meaning304 then eval args meaning214 else eval args meaning300)
  exact select_flag_value _ _ _ _

theorem node306_sources :
    (fun i => table (node306.sources i)) = sourceExprs306 := by
  funext i
  fin_cases i <;> rfl

theorem node306_local (args : Fin 3 → ℕ) :
    node306.evaluate (fun r => eval args (table r)) = eval args node306.meaning := by
  change eval (fun i => eval args (table (node306.sources i))) node306.formula = _
  have h : (fun i => eval args (table (node306.sources i))) =
      (fun i => eval args (sourceExprs306 i)) := by
    funext i
    rw [congrFun node306_sources i]
  rw [h]
  exact node306_value args

theorem node307_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs307 i)) node307.formula =
      eval args node307.meaning := by
  intro args
  rfl

theorem node307_sources :
    (fun i => table (node307.sources i)) = sourceExprs307 := by
  funext i
  fin_cases i <;> rfl

theorem node307_local (args : Fin 3 → ℕ) :
    node307.evaluate (fun r => eval args (table r)) = eval args node307.meaning := by
  change eval (fun i => eval args (table (node307.sources i))) node307.formula = _
  have h : (fun i => eval args (table (node307.sources i))) =
      (fun i => eval args (sourceExprs307 i)) := by
    funext i
    rw [congrFun node307_sources i]
  rw [h]
  exact node307_value args

theorem node308_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs308 i)) node308.formula =
      eval args node308.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning303 ≤ eval args meaning304 then 1 else 0 : ℕ) then eval args meaning215 else eval args meaning302) = (if eval args meaning303 ≤ eval args meaning304 then eval args meaning215 else eval args meaning302)
  exact select_flag_value _ _ _ _

theorem node308_sources :
    (fun i => table (node308.sources i)) = sourceExprs308 := by
  funext i
  fin_cases i <;> rfl

theorem node308_local (args : Fin 3 → ℕ) :
    node308.evaluate (fun r => eval args (table r)) = eval args node308.meaning := by
  change eval (fun i => eval args (table (node308.sources i))) node308.formula = _
  have h : (fun i => eval args (table (node308.sources i))) =
      (fun i => eval args (sourceExprs308 i)) := by
    funext i
    rw [congrFun node308_sources i]
  rw [h]
  exact node308_value args

theorem node309_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs309 i)) node309.formula =
      eval args node309.meaning := by
  intro args
  rfl

theorem node309_sources :
    (fun i => table (node309.sources i)) = sourceExprs309 := by
  funext i
  fin_cases i <;> rfl

theorem node309_local (args : Fin 3 → ℕ) :
    node309.evaluate (fun r => eval args (table r)) = eval args node309.meaning := by
  change eval (fun i => eval args (table (node309.sources i))) node309.formula = _
  have h : (fun i => eval args (table (node309.sources i))) =
      (fun i => eval args (sourceExprs309 i)) := by
    funext i
    rw [congrFun node309_sources i]
  rw [h]
  exact node309_value args

theorem node310_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs310 i)) node310.formula =
      eval args node310.meaning := by
  intro args
  rfl

theorem node310_sources :
    (fun i => table (node310.sources i)) = sourceExprs310 := by
  funext i
  fin_cases i <;> rfl

theorem node310_local (args : Fin 3 → ℕ) :
    node310.evaluate (fun r => eval args (table r)) = eval args node310.meaning := by
  change eval (fun i => eval args (table (node310.sources i))) node310.formula = _
  have h : (fun i => eval args (table (node310.sources i))) =
      (fun i => eval args (sourceExprs310 i)) := by
    funext i
    rw [congrFun node310_sources i]
  rw [h]
  exact node310_value args

theorem node311_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs311 i)) node311.formula =
      eval args node311.meaning := by
  intro args
  rfl

theorem node311_sources :
    (fun i => table (node311.sources i)) = sourceExprs311 := by
  funext i
  fin_cases i <;> rfl

theorem node311_local (args : Fin 3 → ℕ) :
    node311.evaluate (fun r => eval args (table r)) = eval args node311.meaning := by
  change eval (fun i => eval args (table (node311.sources i))) node311.formula = _
  have h : (fun i => eval args (table (node311.sources i))) =
      (fun i => eval args (sourceExprs311 i)) := by
    funext i
    rw [congrFun node311_sources i]
  rw [h]
  exact node311_value args

theorem node312_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs312 i)) node312.formula =
      eval args node312.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning309 ≤ eval args meaning310 then 1 else 0 : ℕ) then eval args meaning209 else eval args meaning306) = (if eval args meaning309 ≤ eval args meaning310 then eval args meaning209 else eval args meaning306)
  exact select_flag_value _ _ _ _

theorem node312_sources :
    (fun i => table (node312.sources i)) = sourceExprs312 := by
  funext i
  fin_cases i <;> rfl

theorem node312_local (args : Fin 3 → ℕ) :
    node312.evaluate (fun r => eval args (table r)) = eval args node312.meaning := by
  change eval (fun i => eval args (table (node312.sources i))) node312.formula = _
  have h : (fun i => eval args (table (node312.sources i))) =
      (fun i => eval args (sourceExprs312 i)) := by
    funext i
    rw [congrFun node312_sources i]
  rw [h]
  exact node312_value args

theorem node313_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs313 i)) node313.formula =
      eval args node313.meaning := by
  intro args
  rfl

theorem node313_sources :
    (fun i => table (node313.sources i)) = sourceExprs313 := by
  funext i
  fin_cases i <;> rfl

theorem node313_local (args : Fin 3 → ℕ) :
    node313.evaluate (fun r => eval args (table r)) = eval args node313.meaning := by
  change eval (fun i => eval args (table (node313.sources i))) node313.formula = _
  have h : (fun i => eval args (table (node313.sources i))) =
      (fun i => eval args (sourceExprs313 i)) := by
    funext i
    rw [congrFun node313_sources i]
  rw [h]
  exact node313_value args

theorem node314_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs314 i)) node314.formula =
      eval args node314.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning309 ≤ eval args meaning310 then 1 else 0 : ℕ) then eval args meaning210 else eval args meaning308) = (if eval args meaning309 ≤ eval args meaning310 then eval args meaning210 else eval args meaning308)
  exact select_flag_value _ _ _ _

theorem node314_sources :
    (fun i => table (node314.sources i)) = sourceExprs314 := by
  funext i
  fin_cases i <;> rfl

theorem node314_local (args : Fin 3 → ℕ) :
    node314.evaluate (fun r => eval args (table r)) = eval args node314.meaning := by
  change eval (fun i => eval args (table (node314.sources i))) node314.formula = _
  have h : (fun i => eval args (table (node314.sources i))) =
      (fun i => eval args (sourceExprs314 i)) := by
    funext i
    rw [congrFun node314_sources i]
  rw [h]
  exact node314_value args

theorem node315_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs315 i)) node315.formula =
      eval args node315.meaning := by
  intro args
  rfl

theorem node315_sources :
    (fun i => table (node315.sources i)) = sourceExprs315 := by
  funext i
  fin_cases i <;> rfl

theorem node315_local (args : Fin 3 → ℕ) :
    node315.evaluate (fun r => eval args (table r)) = eval args node315.meaning := by
  change eval (fun i => eval args (table (node315.sources i))) node315.formula = _
  have h : (fun i => eval args (table (node315.sources i))) =
      (fun i => eval args (sourceExprs315 i)) := by
    funext i
    rw [congrFun node315_sources i]
  rw [h]
  exact node315_value args

theorem node316_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs316 i)) node316.formula =
      eval args node316.meaning := by
  intro args
  rfl

theorem node316_sources :
    (fun i => table (node316.sources i)) = sourceExprs316 := by
  funext i
  fin_cases i <;> rfl

theorem node316_local (args : Fin 3 → ℕ) :
    node316.evaluate (fun r => eval args (table r)) = eval args node316.meaning := by
  change eval (fun i => eval args (table (node316.sources i))) node316.formula = _
  have h : (fun i => eval args (table (node316.sources i))) =
      (fun i => eval args (sourceExprs316 i)) := by
    funext i
    rw [congrFun node316_sources i]
  rw [h]
  exact node316_value args

theorem node317_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs317 i)) node317.formula =
      eval args node317.meaning := by
  intro args
  rfl

theorem node317_sources :
    (fun i => table (node317.sources i)) = sourceExprs317 := by
  funext i
  fin_cases i <;> rfl

theorem node317_local (args : Fin 3 → ℕ) :
    node317.evaluate (fun r => eval args (table r)) = eval args node317.meaning := by
  change eval (fun i => eval args (table (node317.sources i))) node317.formula = _
  have h : (fun i => eval args (table (node317.sources i))) =
      (fun i => eval args (sourceExprs317 i)) := by
    funext i
    rw [congrFun node317_sources i]
  rw [h]
  exact node317_value args

theorem node318_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs318 i)) node318.formula =
      eval args node318.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning315 ≤ eval args meaning316 then 1 else 0 : ℕ) then eval args meaning7 else eval args meaning312) = (if eval args meaning315 ≤ eval args meaning316 then eval args meaning7 else eval args meaning312)
  exact select_flag_value _ _ _ _

theorem node318_sources :
    (fun i => table (node318.sources i)) = sourceExprs318 := by
  funext i
  fin_cases i <;> rfl

theorem node318_local (args : Fin 3 → ℕ) :
    node318.evaluate (fun r => eval args (table r)) = eval args node318.meaning := by
  change eval (fun i => eval args (table (node318.sources i))) node318.formula = _
  have h : (fun i => eval args (table (node318.sources i))) =
      (fun i => eval args (sourceExprs318 i)) := by
    funext i
    rw [congrFun node318_sources i]
  rw [h]
  exact node318_value args

theorem node319_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs319 i)) node319.formula =
      eval args node319.meaning := by
  intro args
  rfl

theorem node319_sources :
    (fun i => table (node319.sources i)) = sourceExprs319 := by
  funext i
  fin_cases i <;> rfl

theorem node319_local (args : Fin 3 → ℕ) :
    node319.evaluate (fun r => eval args (table r)) = eval args node319.meaning := by
  change eval (fun i => eval args (table (node319.sources i))) node319.formula = _
  have h : (fun i => eval args (table (node319.sources i))) =
      (fun i => eval args (sourceExprs319 i)) := by
    funext i
    rw [congrFun node319_sources i]
  rw [h]
  exact node319_value args

theorem node320_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs320 i)) node320.formula =
      eval args node320.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning315 ≤ eval args meaning316 then 1 else 0 : ℕ) then eval args meaning148 else eval args meaning314) = (if eval args meaning315 ≤ eval args meaning316 then eval args meaning148 else eval args meaning314)
  exact select_flag_value _ _ _ _

theorem node320_sources :
    (fun i => table (node320.sources i)) = sourceExprs320 := by
  funext i
  fin_cases i <;> rfl

theorem node320_local (args : Fin 3 → ℕ) :
    node320.evaluate (fun r => eval args (table r)) = eval args node320.meaning := by
  change eval (fun i => eval args (table (node320.sources i))) node320.formula = _
  have h : (fun i => eval args (table (node320.sources i))) =
      (fun i => eval args (sourceExprs320 i)) := by
    funext i
    rw [congrFun node320_sources i]
  rw [h]
  exact node320_value args

theorem node321_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs321 i)) node321.formula =
      eval args node321.meaning := by
  intro args
  rfl

theorem node321_sources :
    (fun i => table (node321.sources i)) = sourceExprs321 := by
  funext i
  fin_cases i <;> rfl

theorem node321_local (args : Fin 3 → ℕ) :
    node321.evaluate (fun r => eval args (table r)) = eval args node321.meaning := by
  change eval (fun i => eval args (table (node321.sources i))) node321.formula = _
  have h : (fun i => eval args (table (node321.sources i))) =
      (fun i => eval args (sourceExprs321 i)) := by
    funext i
    rw [congrFun node321_sources i]
  rw [h]
  exact node321_value args

theorem node322_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs322 i)) node322.formula =
      eval args node322.meaning := by
  intro args
  rfl

theorem node322_sources :
    (fun i => table (node322.sources i)) = sourceExprs322 := by
  funext i
  fin_cases i <;> rfl

theorem node322_local (args : Fin 3 → ℕ) :
    node322.evaluate (fun r => eval args (table r)) = eval args node322.meaning := by
  change eval (fun i => eval args (table (node322.sources i))) node322.formula = _
  have h : (fun i => eval args (table (node322.sources i))) =
      (fun i => eval args (sourceExprs322 i)) := by
    funext i
    rw [congrFun node322_sources i]
  rw [h]
  exact node322_value args

theorem node323_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs323 i)) node323.formula =
      eval args node323.meaning := by
  intro args
  rfl

theorem node323_sources :
    (fun i => table (node323.sources i)) = sourceExprs323 := by
  funext i
  fin_cases i <;> rfl

theorem node323_local (args : Fin 3 → ℕ) :
    node323.evaluate (fun r => eval args (table r)) = eval args node323.meaning := by
  change eval (fun i => eval args (table (node323.sources i))) node323.formula = _
  have h : (fun i => eval args (table (node323.sources i))) =
      (fun i => eval args (sourceExprs323 i)) := by
    funext i
    rw [congrFun node323_sources i]
  rw [h]
  exact node323_value args

theorem node324_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs324 i)) node324.formula =
      eval args node324.meaning := by
  intro args
  rfl

theorem node324_sources :
    (fun i => table (node324.sources i)) = sourceExprs324 := by
  funext i
  fin_cases i <;> rfl

theorem node324_local (args : Fin 3 → ℕ) :
    node324.evaluate (fun r => eval args (table r)) = eval args node324.meaning := by
  change eval (fun i => eval args (table (node324.sources i))) node324.formula = _
  have h : (fun i => eval args (table (node324.sources i))) =
      (fun i => eval args (sourceExprs324 i)) := by
    funext i
    rw [congrFun node324_sources i]
  rw [h]
  exact node324_value args

theorem node325_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs325 i)) node325.formula =
      eval args node325.meaning := by
  intro args
  rfl

theorem node325_sources :
    (fun i => table (node325.sources i)) = sourceExprs325 := by
  funext i
  fin_cases i <;> rfl

theorem node325_local (args : Fin 3 → ℕ) :
    node325.evaluate (fun r => eval args (table r)) = eval args node325.meaning := by
  change eval (fun i => eval args (table (node325.sources i))) node325.formula = _
  have h : (fun i => eval args (table (node325.sources i))) =
      (fun i => eval args (sourceExprs325 i)) := by
    funext i
    rw [congrFun node325_sources i]
  rw [h]
  exact node325_value args

theorem node326_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs326 i)) node326.formula =
      eval args node326.meaning := by
  intro args
  rfl

theorem node326_sources :
    (fun i => table (node326.sources i)) = sourceExprs326 := by
  funext i
  fin_cases i <;> rfl

theorem node326_local (args : Fin 3 → ℕ) :
    node326.evaluate (fun r => eval args (table r)) = eval args node326.meaning := by
  change eval (fun i => eval args (table (node326.sources i))) node326.formula = _
  have h : (fun i => eval args (table (node326.sources i))) =
      (fun i => eval args (sourceExprs326 i)) := by
    funext i
    rw [congrFun node326_sources i]
  rw [h]
  exact node326_value args

theorem node327_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs327 i)) node327.formula =
      eval args node327.meaning := by
  intro args
  rfl

theorem node327_sources :
    (fun i => table (node327.sources i)) = sourceExprs327 := by
  funext i
  fin_cases i <;> rfl

theorem node327_local (args : Fin 3 → ℕ) :
    node327.evaluate (fun r => eval args (table r)) = eval args node327.meaning := by
  change eval (fun i => eval args (table (node327.sources i))) node327.formula = _
  have h : (fun i => eval args (table (node327.sources i))) =
      (fun i => eval args (sourceExprs327 i)) := by
    funext i
    rw [congrFun node327_sources i]
  rw [h]
  exact node327_value args

theorem node328_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs328 i)) node328.formula =
      eval args node328.meaning := by
  intro args
  rfl

theorem node328_sources :
    (fun i => table (node328.sources i)) = sourceExprs328 := by
  funext i
  fin_cases i <;> rfl

theorem node328_local (args : Fin 3 → ℕ) :
    node328.evaluate (fun r => eval args (table r)) = eval args node328.meaning := by
  change eval (fun i => eval args (table (node328.sources i))) node328.formula = _
  have h : (fun i => eval args (table (node328.sources i))) =
      (fun i => eval args (sourceExprs328 i)) := by
    funext i
    rw [congrFun node328_sources i]
  rw [h]
  exact node328_value args

theorem node329_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs329 i)) node329.formula =
      eval args node329.meaning := by
  intro args
  rfl

theorem node329_sources :
    (fun i => table (node329.sources i)) = sourceExprs329 := by
  funext i
  fin_cases i <;> rfl

theorem node329_local (args : Fin 3 → ℕ) :
    node329.evaluate (fun r => eval args (table r)) = eval args node329.meaning := by
  change eval (fun i => eval args (table (node329.sources i))) node329.formula = _
  have h : (fun i => eval args (table (node329.sources i))) =
      (fun i => eval args (sourceExprs329 i)) := by
    funext i
    rw [congrFun node329_sources i]
  rw [h]
  exact node329_value args

theorem node330_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs330 i)) node330.formula =
      eval args node330.meaning := by
  intro args
  rfl

theorem node330_sources :
    (fun i => table (node330.sources i)) = sourceExprs330 := by
  funext i
  fin_cases i <;> rfl

theorem node330_local (args : Fin 3 → ℕ) :
    node330.evaluate (fun r => eval args (table r)) = eval args node330.meaning := by
  change eval (fun i => eval args (table (node330.sources i))) node330.formula = _
  have h : (fun i => eval args (table (node330.sources i))) =
      (fun i => eval args (sourceExprs330 i)) := by
    funext i
    rw [congrFun node330_sources i]
  rw [h]
  exact node330_value args

theorem node331_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs331 i)) node331.formula =
      eval args node331.meaning := by
  intro args
  rfl

theorem node331_sources :
    (fun i => table (node331.sources i)) = sourceExprs331 := by
  funext i
  fin_cases i <;> rfl

theorem node331_local (args : Fin 3 → ℕ) :
    node331.evaluate (fun r => eval args (table r)) = eval args node331.meaning := by
  change eval (fun i => eval args (table (node331.sources i))) node331.formula = _
  have h : (fun i => eval args (table (node331.sources i))) =
      (fun i => eval args (sourceExprs331 i)) := by
    funext i
    rw [congrFun node331_sources i]
  rw [h]
  exact node331_value args

theorem node332_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs332 i)) node332.formula =
      eval args node332.meaning := by
  intro args
  rfl

theorem node332_sources :
    (fun i => table (node332.sources i)) = sourceExprs332 := by
  funext i
  fin_cases i <;> rfl

theorem node332_local (args : Fin 3 → ℕ) :
    node332.evaluate (fun r => eval args (table r)) = eval args node332.meaning := by
  change eval (fun i => eval args (table (node332.sources i))) node332.formula = _
  have h : (fun i => eval args (table (node332.sources i))) =
      (fun i => eval args (sourceExprs332 i)) := by
    funext i
    rw [congrFun node332_sources i]
  rw [h]
  exact node332_value args

end SchurFormal.NativeSchedule.Circuit
