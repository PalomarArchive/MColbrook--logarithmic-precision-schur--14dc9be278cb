module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node213_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs213 i)) node213.formula =
      eval args node213.meaning := by
  intro args
  rfl

theorem node213_sources :
    (fun i => table (node213.sources i)) = sourceExprs213 := by
  funext i
  fin_cases i <;> rfl

theorem node213_local (args : Fin 3 → ℕ) :
    node213.evaluate (fun r => eval args (table r)) = eval args node213.meaning := by
  change eval (fun i => eval args (table (node213.sources i))) node213.formula = _
  have h : (fun i => eval args (table (node213.sources i))) =
      (fun i => eval args (sourceExprs213 i)) := by
    funext i
    rw [congrFun node213_sources i]
  rw [h]
  exact node213_value args

theorem node214_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs214 i)) node214.formula =
      eval args node214.meaning := by
  intro args
  rfl

theorem node214_sources :
    (fun i => table (node214.sources i)) = sourceExprs214 := by
  funext i
  fin_cases i <;> rfl

theorem node214_local (args : Fin 3 → ℕ) :
    node214.evaluate (fun r => eval args (table r)) = eval args node214.meaning := by
  change eval (fun i => eval args (table (node214.sources i))) node214.formula = _
  have h : (fun i => eval args (table (node214.sources i))) =
      (fun i => eval args (sourceExprs214 i)) := by
    funext i
    rw [congrFun node214_sources i]
  rw [h]
  exact node214_value args

theorem node215_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs215 i)) node215.formula =
      eval args node215.meaning := by
  intro args
  rfl

theorem node215_sources :
    (fun i => table (node215.sources i)) = sourceExprs215 := by
  funext i
  fin_cases i <;> rfl

theorem node215_local (args : Fin 3 → ℕ) :
    node215.evaluate (fun r => eval args (table r)) = eval args node215.meaning := by
  change eval (fun i => eval args (table (node215.sources i))) node215.formula = _
  have h : (fun i => eval args (table (node215.sources i))) =
      (fun i => eval args (sourceExprs215 i)) := by
    funext i
    rw [congrFun node215_sources i]
  rw [h]
  exact node215_value args

theorem node216_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs216 i)) node216.formula =
      eval args node216.meaning := by
  intro args
  rfl

theorem node216_sources :
    (fun i => table (node216.sources i)) = sourceExprs216 := by
  funext i
  fin_cases i <;> rfl

theorem node216_local (args : Fin 3 → ℕ) :
    node216.evaluate (fun r => eval args (table r)) = eval args node216.meaning := by
  change eval (fun i => eval args (table (node216.sources i))) node216.formula = _
  have h : (fun i => eval args (table (node216.sources i))) =
      (fun i => eval args (sourceExprs216 i)) := by
    funext i
    rw [congrFun node216_sources i]
  rw [h]
  exact node216_value args

theorem node217_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs217 i)) node217.formula =
      eval args node217.meaning := by
  intro args
  rfl

theorem node217_sources :
    (fun i => table (node217.sources i)) = sourceExprs217 := by
  funext i
  fin_cases i <;> rfl

theorem node217_local (args : Fin 3 → ℕ) :
    node217.evaluate (fun r => eval args (table r)) = eval args node217.meaning := by
  change eval (fun i => eval args (table (node217.sources i))) node217.formula = _
  have h : (fun i => eval args (table (node217.sources i))) =
      (fun i => eval args (sourceExprs217 i)) := by
    funext i
    rw [congrFun node217_sources i]
  rw [h]
  exact node217_value args

theorem node218_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs218 i)) node218.formula =
      eval args node218.meaning := by
  intro args
  rfl

theorem node218_sources :
    (fun i => table (node218.sources i)) = sourceExprs218 := by
  funext i
  fin_cases i <;> rfl

theorem node218_local (args : Fin 3 → ℕ) :
    node218.evaluate (fun r => eval args (table r)) = eval args node218.meaning := by
  change eval (fun i => eval args (table (node218.sources i))) node218.formula = _
  have h : (fun i => eval args (table (node218.sources i))) =
      (fun i => eval args (sourceExprs218 i)) := by
    funext i
    rw [congrFun node218_sources i]
  rw [h]
  exact node218_value args

theorem node219_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs219 i)) node219.formula =
      eval args node219.meaning := by
  intro args
  rfl

theorem node219_sources :
    (fun i => table (node219.sources i)) = sourceExprs219 := by
  funext i
  fin_cases i <;> rfl

theorem node219_local (args : Fin 3 → ℕ) :
    node219.evaluate (fun r => eval args (table r)) = eval args node219.meaning := by
  change eval (fun i => eval args (table (node219.sources i))) node219.formula = _
  have h : (fun i => eval args (table (node219.sources i))) =
      (fun i => eval args (sourceExprs219 i)) := by
    funext i
    rw [congrFun node219_sources i]
  rw [h]
  exact node219_value args

theorem node220_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs220 i)) node220.formula =
      eval args node220.meaning := by
  intro args
  rfl

theorem node220_sources :
    (fun i => table (node220.sources i)) = sourceExprs220 := by
  funext i
  fin_cases i <;> rfl

theorem node220_local (args : Fin 3 → ℕ) :
    node220.evaluate (fun r => eval args (table r)) = eval args node220.meaning := by
  change eval (fun i => eval args (table (node220.sources i))) node220.formula = _
  have h : (fun i => eval args (table (node220.sources i))) =
      (fun i => eval args (sourceExprs220 i)) := by
    funext i
    rw [congrFun node220_sources i]
  rw [h]
  exact node220_value args

theorem node221_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs221 i)) node221.formula =
      eval args node221.meaning := by
  intro args
  rfl

theorem node221_sources :
    (fun i => table (node221.sources i)) = sourceExprs221 := by
  funext i
  fin_cases i <;> rfl

theorem node221_local (args : Fin 3 → ℕ) :
    node221.evaluate (fun r => eval args (table r)) = eval args node221.meaning := by
  change eval (fun i => eval args (table (node221.sources i))) node221.formula = _
  have h : (fun i => eval args (table (node221.sources i))) =
      (fun i => eval args (sourceExprs221 i)) := by
    funext i
    rw [congrFun node221_sources i]
  rw [h]
  exact node221_value args

theorem node222_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs222 i)) node222.formula =
      eval args node222.meaning := by
  intro args
  rfl

theorem node222_sources :
    (fun i => table (node222.sources i)) = sourceExprs222 := by
  funext i
  fin_cases i <;> rfl

theorem node222_local (args : Fin 3 → ℕ) :
    node222.evaluate (fun r => eval args (table r)) = eval args node222.meaning := by
  change eval (fun i => eval args (table (node222.sources i))) node222.formula = _
  have h : (fun i => eval args (table (node222.sources i))) =
      (fun i => eval args (sourceExprs222 i)) := by
    funext i
    rw [congrFun node222_sources i]
  rw [h]
  exact node222_value args

theorem node223_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs223 i)) node223.formula =
      eval args node223.meaning := by
  intro args
  rfl

theorem node223_sources :
    (fun i => table (node223.sources i)) = sourceExprs223 := by
  funext i
  fin_cases i <;> rfl

theorem node223_local (args : Fin 3 → ℕ) :
    node223.evaluate (fun r => eval args (table r)) = eval args node223.meaning := by
  change eval (fun i => eval args (table (node223.sources i))) node223.formula = _
  have h : (fun i => eval args (table (node223.sources i))) =
      (fun i => eval args (sourceExprs223 i)) := by
    funext i
    rw [congrFun node223_sources i]
  rw [h]
  exact node223_value args

theorem node224_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs224 i)) node224.formula =
      eval args node224.meaning := by
  intro args
  rfl

theorem node224_sources :
    (fun i => table (node224.sources i)) = sourceExprs224 := by
  funext i
  fin_cases i <;> rfl

theorem node224_local (args : Fin 3 → ℕ) :
    node224.evaluate (fun r => eval args (table r)) = eval args node224.meaning := by
  change eval (fun i => eval args (table (node224.sources i))) node224.formula = _
  have h : (fun i => eval args (table (node224.sources i))) =
      (fun i => eval args (sourceExprs224 i)) := by
    funext i
    rw [congrFun node224_sources i]
  rw [h]
  exact node224_value args

theorem node225_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs225 i)) node225.formula =
      eval args node225.meaning := by
  intro args
  rfl

theorem node225_sources :
    (fun i => table (node225.sources i)) = sourceExprs225 := by
  funext i
  fin_cases i <;> rfl

theorem node225_local (args : Fin 3 → ℕ) :
    node225.evaluate (fun r => eval args (table r)) = eval args node225.meaning := by
  change eval (fun i => eval args (table (node225.sources i))) node225.formula = _
  have h : (fun i => eval args (table (node225.sources i))) =
      (fun i => eval args (sourceExprs225 i)) := by
    funext i
    rw [congrFun node225_sources i]
  rw [h]
  exact node225_value args

theorem node226_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs226 i)) node226.formula =
      eval args node226.meaning := by
  intro args
  rfl

theorem node226_sources :
    (fun i => table (node226.sources i)) = sourceExprs226 := by
  funext i
  fin_cases i <;> rfl

theorem node226_local (args : Fin 3 → ℕ) :
    node226.evaluate (fun r => eval args (table r)) = eval args node226.meaning := by
  change eval (fun i => eval args (table (node226.sources i))) node226.formula = _
  have h : (fun i => eval args (table (node226.sources i))) =
      (fun i => eval args (sourceExprs226 i)) := by
    funext i
    rw [congrFun node226_sources i]
  rw [h]
  exact node226_value args

theorem node227_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs227 i)) node227.formula =
      eval args node227.meaning := by
  intro args
  rfl

theorem node227_sources :
    (fun i => table (node227.sources i)) = sourceExprs227 := by
  funext i
  fin_cases i <;> rfl

theorem node227_local (args : Fin 3 → ℕ) :
    node227.evaluate (fun r => eval args (table r)) = eval args node227.meaning := by
  change eval (fun i => eval args (table (node227.sources i))) node227.formula = _
  have h : (fun i => eval args (table (node227.sources i))) =
      (fun i => eval args (sourceExprs227 i)) := by
    funext i
    rw [congrFun node227_sources i]
  rw [h]
  exact node227_value args

theorem node228_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs228 i)) node228.formula =
      eval args node228.meaning := by
  intro args
  rfl

theorem node228_sources :
    (fun i => table (node228.sources i)) = sourceExprs228 := by
  funext i
  fin_cases i <;> rfl

theorem node228_local (args : Fin 3 → ℕ) :
    node228.evaluate (fun r => eval args (table r)) = eval args node228.meaning := by
  change eval (fun i => eval args (table (node228.sources i))) node228.formula = _
  have h : (fun i => eval args (table (node228.sources i))) =
      (fun i => eval args (sourceExprs228 i)) := by
    funext i
    rw [congrFun node228_sources i]
  rw [h]
  exact node228_value args

theorem node229_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs229 i)) node229.formula =
      eval args node229.meaning := by
  intro args
  rfl

theorem node229_sources :
    (fun i => table (node229.sources i)) = sourceExprs229 := by
  funext i
  fin_cases i <;> rfl

theorem node229_local (args : Fin 3 → ℕ) :
    node229.evaluate (fun r => eval args (table r)) = eval args node229.meaning := by
  change eval (fun i => eval args (table (node229.sources i))) node229.formula = _
  have h : (fun i => eval args (table (node229.sources i))) =
      (fun i => eval args (sourceExprs229 i)) := by
    funext i
    rw [congrFun node229_sources i]
  rw [h]
  exact node229_value args

theorem node230_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs230 i)) node230.formula =
      eval args node230.meaning := by
  intro args
  rfl

theorem node230_sources :
    (fun i => table (node230.sources i)) = sourceExprs230 := by
  funext i
  fin_cases i <;> rfl

theorem node230_local (args : Fin 3 → ℕ) :
    node230.evaluate (fun r => eval args (table r)) = eval args node230.meaning := by
  change eval (fun i => eval args (table (node230.sources i))) node230.formula = _
  have h : (fun i => eval args (table (node230.sources i))) =
      (fun i => eval args (sourceExprs230 i)) := by
    funext i
    rw [congrFun node230_sources i]
  rw [h]
  exact node230_value args

theorem node231_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs231 i)) node231.formula =
      eval args node231.meaning := by
  intro args
  rfl

theorem node231_sources :
    (fun i => table (node231.sources i)) = sourceExprs231 := by
  funext i
  fin_cases i <;> rfl

theorem node231_local (args : Fin 3 → ℕ) :
    node231.evaluate (fun r => eval args (table r)) = eval args node231.meaning := by
  change eval (fun i => eval args (table (node231.sources i))) node231.formula = _
  have h : (fun i => eval args (table (node231.sources i))) =
      (fun i => eval args (sourceExprs231 i)) := by
    funext i
    rw [congrFun node231_sources i]
  rw [h]
  exact node231_value args

theorem node232_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs232 i)) node232.formula =
      eval args node232.meaning := by
  intro args
  rfl

theorem node232_sources :
    (fun i => table (node232.sources i)) = sourceExprs232 := by
  funext i
  fin_cases i <;> rfl

theorem node232_local (args : Fin 3 → ℕ) :
    node232.evaluate (fun r => eval args (table r)) = eval args node232.meaning := by
  change eval (fun i => eval args (table (node232.sources i))) node232.formula = _
  have h : (fun i => eval args (table (node232.sources i))) =
      (fun i => eval args (sourceExprs232 i)) := by
    funext i
    rw [congrFun node232_sources i]
  rw [h]
  exact node232_value args

theorem node233_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs233 i)) node233.formula =
      eval args node233.meaning := by
  intro args
  rfl

theorem node233_sources :
    (fun i => table (node233.sources i)) = sourceExprs233 := by
  funext i
  fin_cases i <;> rfl

theorem node233_local (args : Fin 3 → ℕ) :
    node233.evaluate (fun r => eval args (table r)) = eval args node233.meaning := by
  change eval (fun i => eval args (table (node233.sources i))) node233.formula = _
  have h : (fun i => eval args (table (node233.sources i))) =
      (fun i => eval args (sourceExprs233 i)) := by
    funext i
    rw [congrFun node233_sources i]
  rw [h]
  exact node233_value args

theorem node234_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs234 i)) node234.formula =
      eval args node234.meaning := by
  intro args
  rfl

theorem node234_sources :
    (fun i => table (node234.sources i)) = sourceExprs234 := by
  funext i
  fin_cases i <;> rfl

theorem node234_local (args : Fin 3 → ℕ) :
    node234.evaluate (fun r => eval args (table r)) = eval args node234.meaning := by
  change eval (fun i => eval args (table (node234.sources i))) node234.formula = _
  have h : (fun i => eval args (table (node234.sources i))) =
      (fun i => eval args (sourceExprs234 i)) := by
    funext i
    rw [congrFun node234_sources i]
  rw [h]
  exact node234_value args

theorem node235_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs235 i)) node235.formula =
      eval args node235.meaning := by
  intro args
  rfl

theorem node235_sources :
    (fun i => table (node235.sources i)) = sourceExprs235 := by
  funext i
  fin_cases i <;> rfl

theorem node235_local (args : Fin 3 → ℕ) :
    node235.evaluate (fun r => eval args (table r)) = eval args node235.meaning := by
  change eval (fun i => eval args (table (node235.sources i))) node235.formula = _
  have h : (fun i => eval args (table (node235.sources i))) =
      (fun i => eval args (sourceExprs235 i)) := by
    funext i
    rw [congrFun node235_sources i]
  rw [h]
  exact node235_value args

theorem node236_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs236 i)) node236.formula =
      eval args node236.meaning := by
  intro args
  rfl

theorem node236_sources :
    (fun i => table (node236.sources i)) = sourceExprs236 := by
  funext i
  fin_cases i <;> rfl

theorem node236_local (args : Fin 3 → ℕ) :
    node236.evaluate (fun r => eval args (table r)) = eval args node236.meaning := by
  change eval (fun i => eval args (table (node236.sources i))) node236.formula = _
  have h : (fun i => eval args (table (node236.sources i))) =
      (fun i => eval args (sourceExprs236 i)) := by
    funext i
    rw [congrFun node236_sources i]
  rw [h]
  exact node236_value args

theorem node237_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs237 i)) node237.formula =
      eval args node237.meaning := by
  intro args
  rfl

theorem node237_sources :
    (fun i => table (node237.sources i)) = sourceExprs237 := by
  funext i
  fin_cases i <;> rfl

theorem node237_local (args : Fin 3 → ℕ) :
    node237.evaluate (fun r => eval args (table r)) = eval args node237.meaning := by
  change eval (fun i => eval args (table (node237.sources i))) node237.formula = _
  have h : (fun i => eval args (table (node237.sources i))) =
      (fun i => eval args (sourceExprs237 i)) := by
    funext i
    rw [congrFun node237_sources i]
  rw [h]
  exact node237_value args

theorem node238_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs238 i)) node238.formula =
      eval args node238.meaning := by
  intro args
  rfl

theorem node238_sources :
    (fun i => table (node238.sources i)) = sourceExprs238 := by
  funext i
  fin_cases i <;> rfl

theorem node238_local (args : Fin 3 → ℕ) :
    node238.evaluate (fun r => eval args (table r)) = eval args node238.meaning := by
  change eval (fun i => eval args (table (node238.sources i))) node238.formula = _
  have h : (fun i => eval args (table (node238.sources i))) =
      (fun i => eval args (sourceExprs238 i)) := by
    funext i
    rw [congrFun node238_sources i]
  rw [h]
  exact node238_value args

theorem node239_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs239 i)) node239.formula =
      eval args node239.meaning := by
  intro args
  rfl

theorem node239_sources :
    (fun i => table (node239.sources i)) = sourceExprs239 := by
  funext i
  fin_cases i <;> rfl

theorem node239_local (args : Fin 3 → ℕ) :
    node239.evaluate (fun r => eval args (table r)) = eval args node239.meaning := by
  change eval (fun i => eval args (table (node239.sources i))) node239.formula = _
  have h : (fun i => eval args (table (node239.sources i))) =
      (fun i => eval args (sourceExprs239 i)) := by
    funext i
    rw [congrFun node239_sources i]
  rw [h]
  exact node239_value args

theorem node240_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs240 i)) node240.formula =
      eval args node240.meaning := by
  intro args
  rfl

theorem node240_sources :
    (fun i => table (node240.sources i)) = sourceExprs240 := by
  funext i
  fin_cases i <;> rfl

theorem node240_local (args : Fin 3 → ℕ) :
    node240.evaluate (fun r => eval args (table r)) = eval args node240.meaning := by
  change eval (fun i => eval args (table (node240.sources i))) node240.formula = _
  have h : (fun i => eval args (table (node240.sources i))) =
      (fun i => eval args (sourceExprs240 i)) := by
    funext i
    rw [congrFun node240_sources i]
  rw [h]
  exact node240_value args

theorem node241_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs241 i)) node241.formula =
      eval args node241.meaning := by
  intro args
  rfl

theorem node241_sources :
    (fun i => table (node241.sources i)) = sourceExprs241 := by
  funext i
  fin_cases i <;> rfl

theorem node241_local (args : Fin 3 → ℕ) :
    node241.evaluate (fun r => eval args (table r)) = eval args node241.meaning := by
  change eval (fun i => eval args (table (node241.sources i))) node241.formula = _
  have h : (fun i => eval args (table (node241.sources i))) =
      (fun i => eval args (sourceExprs241 i)) := by
    funext i
    rw [congrFun node241_sources i]
  rw [h]
  exact node241_value args

theorem node242_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs242 i)) node242.formula =
      eval args node242.meaning := by
  intro args
  rfl

theorem node242_sources :
    (fun i => table (node242.sources i)) = sourceExprs242 := by
  funext i
  fin_cases i <;> rfl

theorem node242_local (args : Fin 3 → ℕ) :
    node242.evaluate (fun r => eval args (table r)) = eval args node242.meaning := by
  change eval (fun i => eval args (table (node242.sources i))) node242.formula = _
  have h : (fun i => eval args (table (node242.sources i))) =
      (fun i => eval args (sourceExprs242 i)) := by
    funext i
    rw [congrFun node242_sources i]
  rw [h]
  exact node242_value args

end SchurFormal.NativeSchedule.Circuit
