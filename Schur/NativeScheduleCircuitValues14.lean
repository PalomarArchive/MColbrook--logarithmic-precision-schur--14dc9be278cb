module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node423_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs423 i)) node423.formula =
      eval args node423.meaning := by
  intro args
  rfl

theorem node423_sources :
    (fun i => table (node423.sources i)) = sourceExprs423 := by
  funext i
  fin_cases i <;> rfl

theorem node423_local (args : Fin 3 → ℕ) :
    node423.evaluate (fun r => eval args (table r)) = eval args node423.meaning := by
  change eval (fun i => eval args (table (node423.sources i))) node423.formula = _
  have h : (fun i => eval args (table (node423.sources i))) =
      (fun i => eval args (sourceExprs423 i)) := by
    funext i
    rw [congrFun node423_sources i]
  rw [h]
  exact node423_value args

theorem node424_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs424 i)) node424.formula =
      eval args node424.meaning := by
  intro args
  rfl

theorem node424_sources :
    (fun i => table (node424.sources i)) = sourceExprs424 := by
  funext i
  fin_cases i <;> rfl

theorem node424_local (args : Fin 3 → ℕ) :
    node424.evaluate (fun r => eval args (table r)) = eval args node424.meaning := by
  change eval (fun i => eval args (table (node424.sources i))) node424.formula = _
  have h : (fun i => eval args (table (node424.sources i))) =
      (fun i => eval args (sourceExprs424 i)) := by
    funext i
    rw [congrFun node424_sources i]
  rw [h]
  exact node424_value args

theorem node425_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs425 i)) node425.formula =
      eval args node425.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning422 ≤ eval args meaning423 then 1 else 0 : ℕ) then eval args meaning419 else eval args (.input 0)) = (if eval args meaning422 ≤ eval args meaning423 then eval args meaning419 else eval args (.input 0))
  exact select_flag_value _ _ _ _

theorem node425_sources :
    (fun i => table (node425.sources i)) = sourceExprs425 := by
  funext i
  fin_cases i <;> rfl

theorem node425_local (args : Fin 3 → ℕ) :
    node425.evaluate (fun r => eval args (table r)) = eval args node425.meaning := by
  change eval (fun i => eval args (table (node425.sources i))) node425.formula = _
  have h : (fun i => eval args (table (node425.sources i))) =
      (fun i => eval args (sourceExprs425 i)) := by
    funext i
    rw [congrFun node425_sources i]
  rw [h]
  exact node425_value args

theorem node426_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs426 i)) node426.formula =
      eval args node426.meaning := by
  intro args
  rfl

theorem node426_sources :
    (fun i => table (node426.sources i)) = sourceExprs426 := by
  funext i
  fin_cases i <;> rfl

theorem node426_local (args : Fin 3 → ℕ) :
    node426.evaluate (fun r => eval args (table r)) = eval args node426.meaning := by
  change eval (fun i => eval args (table (node426.sources i))) node426.formula = _
  have h : (fun i => eval args (table (node426.sources i))) =
      (fun i => eval args (sourceExprs426 i)) := by
    funext i
    rw [congrFun node426_sources i]
  rw [h]
  exact node426_value args

theorem node427_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs427 i)) node427.formula =
      eval args node427.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning422 ≤ eval args meaning423 then 1 else 0 : ℕ) then eval args meaning421 else eval args meaning3) = (if eval args meaning422 ≤ eval args meaning423 then eval args meaning421 else eval args meaning3)
  exact select_flag_value _ _ _ _

theorem node427_sources :
    (fun i => table (node427.sources i)) = sourceExprs427 := by
  funext i
  fin_cases i <;> rfl

theorem node427_local (args : Fin 3 → ℕ) :
    node427.evaluate (fun r => eval args (table r)) = eval args node427.meaning := by
  change eval (fun i => eval args (table (node427.sources i))) node427.formula = _
  have h : (fun i => eval args (table (node427.sources i))) =
      (fun i => eval args (sourceExprs427 i)) := by
    funext i
    rw [congrFun node427_sources i]
  rw [h]
  exact node427_value args

theorem node428_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs428 i)) node428.formula =
      eval args node428.meaning := by
  intro args
  rfl

theorem node428_sources :
    (fun i => table (node428.sources i)) = sourceExprs428 := by
  funext i
  fin_cases i <;> rfl

theorem node428_local (args : Fin 3 → ℕ) :
    node428.evaluate (fun r => eval args (table r)) = eval args node428.meaning := by
  change eval (fun i => eval args (table (node428.sources i))) node428.formula = _
  have h : (fun i => eval args (table (node428.sources i))) =
      (fun i => eval args (sourceExprs428 i)) := by
    funext i
    rw [congrFun node428_sources i]
  rw [h]
  exact node428_value args

theorem node429_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs429 i)) node429.formula =
      eval args node429.meaning := by
  intro args
  rfl

theorem node429_sources :
    (fun i => table (node429.sources i)) = sourceExprs429 := by
  funext i
  fin_cases i <;> rfl

theorem node429_local (args : Fin 3 → ℕ) :
    node429.evaluate (fun r => eval args (table r)) = eval args node429.meaning := by
  change eval (fun i => eval args (table (node429.sources i))) node429.formula = _
  have h : (fun i => eval args (table (node429.sources i))) =
      (fun i => eval args (sourceExprs429 i)) := by
    funext i
    rw [congrFun node429_sources i]
  rw [h]
  exact node429_value args

theorem node430_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs430 i)) node430.formula =
      eval args node430.meaning := by
  intro args
  rfl

theorem node430_sources :
    (fun i => table (node430.sources i)) = sourceExprs430 := by
  funext i
  fin_cases i <;> rfl

theorem node430_local (args : Fin 3 → ℕ) :
    node430.evaluate (fun r => eval args (table r)) = eval args node430.meaning := by
  change eval (fun i => eval args (table (node430.sources i))) node430.formula = _
  have h : (fun i => eval args (table (node430.sources i))) =
      (fun i => eval args (sourceExprs430 i)) := by
    funext i
    rw [congrFun node430_sources i]
  rw [h]
  exact node430_value args

theorem node431_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs431 i)) node431.formula =
      eval args node431.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning428 ≤ eval args meaning429 then 1 else 0 : ℕ) then eval args meaning425 else eval args meaning361) = (if eval args meaning428 ≤ eval args meaning429 then eval args meaning425 else eval args meaning361)
  exact select_flag_value _ _ _ _

theorem node431_sources :
    (fun i => table (node431.sources i)) = sourceExprs431 := by
  funext i
  fin_cases i <;> rfl

theorem node431_local (args : Fin 3 → ℕ) :
    node431.evaluate (fun r => eval args (table r)) = eval args node431.meaning := by
  change eval (fun i => eval args (table (node431.sources i))) node431.formula = _
  have h : (fun i => eval args (table (node431.sources i))) =
      (fun i => eval args (sourceExprs431 i)) := by
    funext i
    rw [congrFun node431_sources i]
  rw [h]
  exact node431_value args

theorem node432_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs432 i)) node432.formula =
      eval args node432.meaning := by
  intro args
  rfl

theorem node432_sources :
    (fun i => table (node432.sources i)) = sourceExprs432 := by
  funext i
  fin_cases i <;> rfl

theorem node432_local (args : Fin 3 → ℕ) :
    node432.evaluate (fun r => eval args (table r)) = eval args node432.meaning := by
  change eval (fun i => eval args (table (node432.sources i))) node432.formula = _
  have h : (fun i => eval args (table (node432.sources i))) =
      (fun i => eval args (sourceExprs432 i)) := by
    funext i
    rw [congrFun node432_sources i]
  rw [h]
  exact node432_value args

theorem node433_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs433 i)) node433.formula =
      eval args node433.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning428 ≤ eval args meaning429 then 1 else 0 : ℕ) then eval args meaning427 else eval args meaning362) = (if eval args meaning428 ≤ eval args meaning429 then eval args meaning427 else eval args meaning362)
  exact select_flag_value _ _ _ _

theorem node433_sources :
    (fun i => table (node433.sources i)) = sourceExprs433 := by
  funext i
  fin_cases i <;> rfl

theorem node433_local (args : Fin 3 → ℕ) :
    node433.evaluate (fun r => eval args (table r)) = eval args node433.meaning := by
  change eval (fun i => eval args (table (node433.sources i))) node433.formula = _
  have h : (fun i => eval args (table (node433.sources i))) =
      (fun i => eval args (sourceExprs433 i)) := by
    funext i
    rw [congrFun node433_sources i]
  rw [h]
  exact node433_value args

theorem node434_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs434 i)) node434.formula =
      eval args node434.meaning := by
  intro args
  rfl

theorem node434_sources :
    (fun i => table (node434.sources i)) = sourceExprs434 := by
  funext i
  fin_cases i <;> rfl

theorem node434_local (args : Fin 3 → ℕ) :
    node434.evaluate (fun r => eval args (table r)) = eval args node434.meaning := by
  change eval (fun i => eval args (table (node434.sources i))) node434.formula = _
  have h : (fun i => eval args (table (node434.sources i))) =
      (fun i => eval args (sourceExprs434 i)) := by
    funext i
    rw [congrFun node434_sources i]
  rw [h]
  exact node434_value args

theorem node435_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs435 i)) node435.formula =
      eval args node435.meaning := by
  intro args
  rfl

theorem node435_sources :
    (fun i => table (node435.sources i)) = sourceExprs435 := by
  funext i
  fin_cases i <;> rfl

theorem node435_local (args : Fin 3 → ℕ) :
    node435.evaluate (fun r => eval args (table r)) = eval args node435.meaning := by
  change eval (fun i => eval args (table (node435.sources i))) node435.formula = _
  have h : (fun i => eval args (table (node435.sources i))) =
      (fun i => eval args (sourceExprs435 i)) := by
    funext i
    rw [congrFun node435_sources i]
  rw [h]
  exact node435_value args

theorem node436_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs436 i)) node436.formula =
      eval args node436.meaning := by
  intro args
  rfl

theorem node436_sources :
    (fun i => table (node436.sources i)) = sourceExprs436 := by
  funext i
  fin_cases i <;> rfl

theorem node436_local (args : Fin 3 → ℕ) :
    node436.evaluate (fun r => eval args (table r)) = eval args node436.meaning := by
  change eval (fun i => eval args (table (node436.sources i))) node436.formula = _
  have h : (fun i => eval args (table (node436.sources i))) =
      (fun i => eval args (sourceExprs436 i)) := by
    funext i
    rw [congrFun node436_sources i]
  rw [h]
  exact node436_value args

theorem node437_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs437 i)) node437.formula =
      eval args node437.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning434 ≤ eval args meaning435 then 1 else 0 : ℕ) then eval args meaning431 else eval args meaning360) = (if eval args meaning434 ≤ eval args meaning435 then eval args meaning431 else eval args meaning360)
  exact select_flag_value _ _ _ _

theorem node437_sources :
    (fun i => table (node437.sources i)) = sourceExprs437 := by
  funext i
  fin_cases i <;> rfl

theorem node437_local (args : Fin 3 → ℕ) :
    node437.evaluate (fun r => eval args (table r)) = eval args node437.meaning := by
  change eval (fun i => eval args (table (node437.sources i))) node437.formula = _
  have h : (fun i => eval args (table (node437.sources i))) =
      (fun i => eval args (sourceExprs437 i)) := by
    funext i
    rw [congrFun node437_sources i]
  rw [h]
  exact node437_value args

theorem node438_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs438 i)) node438.formula =
      eval args node438.meaning := by
  intro args
  rfl

theorem node438_sources :
    (fun i => table (node438.sources i)) = sourceExprs438 := by
  funext i
  fin_cases i <;> rfl

theorem node438_local (args : Fin 3 → ℕ) :
    node438.evaluate (fun r => eval args (table r)) = eval args node438.meaning := by
  change eval (fun i => eval args (table (node438.sources i))) node438.formula = _
  have h : (fun i => eval args (table (node438.sources i))) =
      (fun i => eval args (sourceExprs438 i)) := by
    funext i
    rw [congrFun node438_sources i]
  rw [h]
  exact node438_value args

theorem node439_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs439 i)) node439.formula =
      eval args node439.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning434 ≤ eval args meaning435 then 1 else 0 : ℕ) then eval args meaning433 else eval args meaning3) = (if eval args meaning434 ≤ eval args meaning435 then eval args meaning433 else eval args meaning3)
  exact select_flag_value _ _ _ _

theorem node439_sources :
    (fun i => table (node439.sources i)) = sourceExprs439 := by
  funext i
  fin_cases i <;> rfl

theorem node439_local (args : Fin 3 → ℕ) :
    node439.evaluate (fun r => eval args (table r)) = eval args node439.meaning := by
  change eval (fun i => eval args (table (node439.sources i))) node439.formula = _
  have h : (fun i => eval args (table (node439.sources i))) =
      (fun i => eval args (sourceExprs439 i)) := by
    funext i
    rw [congrFun node439_sources i]
  rw [h]
  exact node439_value args

theorem node440_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs440 i)) node440.formula =
      eval args node440.meaning := by
  intro args
  rfl

theorem node440_sources :
    (fun i => table (node440.sources i)) = sourceExprs440 := by
  funext i
  fin_cases i <;> rfl

theorem node440_local (args : Fin 3 → ℕ) :
    node440.evaluate (fun r => eval args (table r)) = eval args node440.meaning := by
  change eval (fun i => eval args (table (node440.sources i))) node440.formula = _
  have h : (fun i => eval args (table (node440.sources i))) =
      (fun i => eval args (sourceExprs440 i)) := by
    funext i
    rw [congrFun node440_sources i]
  rw [h]
  exact node440_value args

end SchurFormal.NativeSchedule.Circuit
