module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node33_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs33 i)) node33.formula =
      eval args node33.meaning := by
  intro args
  rfl

theorem node33_sources :
    (fun i => table (node33.sources i)) = sourceExprs33 := by
  funext i
  fin_cases i <;> rfl

theorem node33_local (args : Fin 3 → ℕ) :
    node33.evaluate (fun r => eval args (table r)) = eval args node33.meaning := by
  change eval (fun i => eval args (table (node33.sources i))) node33.formula = _
  have h : (fun i => eval args (table (node33.sources i))) =
      (fun i => eval args (sourceExprs33 i)) := by
    funext i
    rw [congrFun node33_sources i]
  rw [h]
  exact node33_value args

theorem node34_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs34 i)) node34.formula =
      eval args node34.meaning := by
  intro args
  rfl

theorem node34_sources :
    (fun i => table (node34.sources i)) = sourceExprs34 := by
  funext i
  fin_cases i <;> rfl

theorem node34_local (args : Fin 3 → ℕ) :
    node34.evaluate (fun r => eval args (table r)) = eval args node34.meaning := by
  change eval (fun i => eval args (table (node34.sources i))) node34.formula = _
  have h : (fun i => eval args (table (node34.sources i))) =
      (fun i => eval args (sourceExprs34 i)) := by
    funext i
    rw [congrFun node34_sources i]
  rw [h]
  exact node34_value args

theorem node35_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs35 i)) node35.formula =
      eval args node35.meaning := by
  intro args
  rfl

theorem node35_sources :
    (fun i => table (node35.sources i)) = sourceExprs35 := by
  funext i
  fin_cases i <;> rfl

theorem node35_local (args : Fin 3 → ℕ) :
    node35.evaluate (fun r => eval args (table r)) = eval args node35.meaning := by
  change eval (fun i => eval args (table (node35.sources i))) node35.formula = _
  have h : (fun i => eval args (table (node35.sources i))) =
      (fun i => eval args (sourceExprs35 i)) := by
    funext i
    rw [congrFun node35_sources i]
  rw [h]
  exact node35_value args

theorem node36_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs36 i)) node36.formula =
      eval args node36.meaning := by
  intro args
  rfl

theorem node36_sources :
    (fun i => table (node36.sources i)) = sourceExprs36 := by
  funext i
  fin_cases i <;> rfl

theorem node36_local (args : Fin 3 → ℕ) :
    node36.evaluate (fun r => eval args (table r)) = eval args node36.meaning := by
  change eval (fun i => eval args (table (node36.sources i))) node36.formula = _
  have h : (fun i => eval args (table (node36.sources i))) =
      (fun i => eval args (sourceExprs36 i)) := by
    funext i
    rw [congrFun node36_sources i]
  rw [h]
  exact node36_value args

theorem node37_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs37 i)) node37.formula =
      eval args node37.meaning := by
  intro args
  rfl

theorem node37_sources :
    (fun i => table (node37.sources i)) = sourceExprs37 := by
  funext i
  fin_cases i <;> rfl

theorem node37_local (args : Fin 3 → ℕ) :
    node37.evaluate (fun r => eval args (table r)) = eval args node37.meaning := by
  change eval (fun i => eval args (table (node37.sources i))) node37.formula = _
  have h : (fun i => eval args (table (node37.sources i))) =
      (fun i => eval args (sourceExprs37 i)) := by
    funext i
    rw [congrFun node37_sources i]
  rw [h]
  exact node37_value args

theorem node38_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs38 i)) node38.formula =
      eval args node38.meaning := by
  intro args
  rfl

theorem node38_sources :
    (fun i => table (node38.sources i)) = sourceExprs38 := by
  funext i
  fin_cases i <;> rfl

theorem node38_local (args : Fin 3 → ℕ) :
    node38.evaluate (fun r => eval args (table r)) = eval args node38.meaning := by
  change eval (fun i => eval args (table (node38.sources i))) node38.formula = _
  have h : (fun i => eval args (table (node38.sources i))) =
      (fun i => eval args (sourceExprs38 i)) := by
    funext i
    rw [congrFun node38_sources i]
  rw [h]
  exact node38_value args

theorem node39_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs39 i)) node39.formula =
      eval args node39.meaning := by
  intro args
  rfl

theorem node39_sources :
    (fun i => table (node39.sources i)) = sourceExprs39 := by
  funext i
  fin_cases i <;> rfl

theorem node39_local (args : Fin 3 → ℕ) :
    node39.evaluate (fun r => eval args (table r)) = eval args node39.meaning := by
  change eval (fun i => eval args (table (node39.sources i))) node39.formula = _
  have h : (fun i => eval args (table (node39.sources i))) =
      (fun i => eval args (sourceExprs39 i)) := by
    funext i
    rw [congrFun node39_sources i]
  rw [h]
  exact node39_value args

theorem node40_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs40 i)) node40.formula =
      eval args node40.meaning := by
  intro args
  rfl

theorem node40_sources :
    (fun i => table (node40.sources i)) = sourceExprs40 := by
  funext i
  fin_cases i <;> rfl

theorem node40_local (args : Fin 3 → ℕ) :
    node40.evaluate (fun r => eval args (table r)) = eval args node40.meaning := by
  change eval (fun i => eval args (table (node40.sources i))) node40.formula = _
  have h : (fun i => eval args (table (node40.sources i))) =
      (fun i => eval args (sourceExprs40 i)) := by
    funext i
    rw [congrFun node40_sources i]
  rw [h]
  exact node40_value args

theorem node41_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs41 i)) node41.formula =
      eval args node41.meaning := by
  intro args
  rfl

theorem node41_sources :
    (fun i => table (node41.sources i)) = sourceExprs41 := by
  funext i
  fin_cases i <;> rfl

theorem node41_local (args : Fin 3 → ℕ) :
    node41.evaluate (fun r => eval args (table r)) = eval args node41.meaning := by
  change eval (fun i => eval args (table (node41.sources i))) node41.formula = _
  have h : (fun i => eval args (table (node41.sources i))) =
      (fun i => eval args (sourceExprs41 i)) := by
    funext i
    rw [congrFun node41_sources i]
  rw [h]
  exact node41_value args

theorem node42_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs42 i)) node42.formula =
      eval args node42.meaning := by
  intro args
  rfl

theorem node42_sources :
    (fun i => table (node42.sources i)) = sourceExprs42 := by
  funext i
  fin_cases i <;> rfl

theorem node42_local (args : Fin 3 → ℕ) :
    node42.evaluate (fun r => eval args (table r)) = eval args node42.meaning := by
  change eval (fun i => eval args (table (node42.sources i))) node42.formula = _
  have h : (fun i => eval args (table (node42.sources i))) =
      (fun i => eval args (sourceExprs42 i)) := by
    funext i
    rw [congrFun node42_sources i]
  rw [h]
  exact node42_value args

theorem node43_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs43 i)) node43.formula =
      eval args node43.meaning := by
  intro args
  rfl

theorem node43_sources :
    (fun i => table (node43.sources i)) = sourceExprs43 := by
  funext i
  fin_cases i <;> rfl

theorem node43_local (args : Fin 3 → ℕ) :
    node43.evaluate (fun r => eval args (table r)) = eval args node43.meaning := by
  change eval (fun i => eval args (table (node43.sources i))) node43.formula = _
  have h : (fun i => eval args (table (node43.sources i))) =
      (fun i => eval args (sourceExprs43 i)) := by
    funext i
    rw [congrFun node43_sources i]
  rw [h]
  exact node43_value args

theorem node44_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs44 i)) node44.formula =
      eval args node44.meaning := by
  intro args
  rfl

theorem node44_sources :
    (fun i => table (node44.sources i)) = sourceExprs44 := by
  funext i
  fin_cases i <;> rfl

theorem node44_local (args : Fin 3 → ℕ) :
    node44.evaluate (fun r => eval args (table r)) = eval args node44.meaning := by
  change eval (fun i => eval args (table (node44.sources i))) node44.formula = _
  have h : (fun i => eval args (table (node44.sources i))) =
      (fun i => eval args (sourceExprs44 i)) := by
    funext i
    rw [congrFun node44_sources i]
  rw [h]
  exact node44_value args

theorem node45_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs45 i)) node45.formula =
      eval args node45.meaning := by
  intro args
  rfl

theorem node45_sources :
    (fun i => table (node45.sources i)) = sourceExprs45 := by
  funext i
  fin_cases i <;> rfl

theorem node45_local (args : Fin 3 → ℕ) :
    node45.evaluate (fun r => eval args (table r)) = eval args node45.meaning := by
  change eval (fun i => eval args (table (node45.sources i))) node45.formula = _
  have h : (fun i => eval args (table (node45.sources i))) =
      (fun i => eval args (sourceExprs45 i)) := by
    funext i
    rw [congrFun node45_sources i]
  rw [h]
  exact node45_value args

theorem node46_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs46 i)) node46.formula =
      eval args node46.meaning := by
  intro args
  rfl

theorem node46_sources :
    (fun i => table (node46.sources i)) = sourceExprs46 := by
  funext i
  fin_cases i <;> rfl

theorem node46_local (args : Fin 3 → ℕ) :
    node46.evaluate (fun r => eval args (table r)) = eval args node46.meaning := by
  change eval (fun i => eval args (table (node46.sources i))) node46.formula = _
  have h : (fun i => eval args (table (node46.sources i))) =
      (fun i => eval args (sourceExprs46 i)) := by
    funext i
    rw [congrFun node46_sources i]
  rw [h]
  exact node46_value args

theorem node47_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs47 i)) node47.formula =
      eval args node47.meaning := by
  intro args
  rfl

theorem node47_sources :
    (fun i => table (node47.sources i)) = sourceExprs47 := by
  funext i
  fin_cases i <;> rfl

theorem node47_local (args : Fin 3 → ℕ) :
    node47.evaluate (fun r => eval args (table r)) = eval args node47.meaning := by
  change eval (fun i => eval args (table (node47.sources i))) node47.formula = _
  have h : (fun i => eval args (table (node47.sources i))) =
      (fun i => eval args (sourceExprs47 i)) := by
    funext i
    rw [congrFun node47_sources i]
  rw [h]
  exact node47_value args

theorem node48_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs48 i)) node48.formula =
      eval args node48.meaning := by
  intro args
  rfl

theorem node48_sources :
    (fun i => table (node48.sources i)) = sourceExprs48 := by
  funext i
  fin_cases i <;> rfl

theorem node48_local (args : Fin 3 → ℕ) :
    node48.evaluate (fun r => eval args (table r)) = eval args node48.meaning := by
  change eval (fun i => eval args (table (node48.sources i))) node48.formula = _
  have h : (fun i => eval args (table (node48.sources i))) =
      (fun i => eval args (sourceExprs48 i)) := by
    funext i
    rw [congrFun node48_sources i]
  rw [h]
  exact node48_value args

theorem node49_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs49 i)) node49.formula =
      eval args node49.meaning := by
  intro args
  rfl

theorem node49_sources :
    (fun i => table (node49.sources i)) = sourceExprs49 := by
  funext i
  fin_cases i <;> rfl

theorem node49_local (args : Fin 3 → ℕ) :
    node49.evaluate (fun r => eval args (table r)) = eval args node49.meaning := by
  change eval (fun i => eval args (table (node49.sources i))) node49.formula = _
  have h : (fun i => eval args (table (node49.sources i))) =
      (fun i => eval args (sourceExprs49 i)) := by
    funext i
    rw [congrFun node49_sources i]
  rw [h]
  exact node49_value args

theorem node50_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs50 i)) node50.formula =
      eval args node50.meaning := by
  intro args
  rfl

theorem node50_sources :
    (fun i => table (node50.sources i)) = sourceExprs50 := by
  funext i
  fin_cases i <;> rfl

theorem node50_local (args : Fin 3 → ℕ) :
    node50.evaluate (fun r => eval args (table r)) = eval args node50.meaning := by
  change eval (fun i => eval args (table (node50.sources i))) node50.formula = _
  have h : (fun i => eval args (table (node50.sources i))) =
      (fun i => eval args (sourceExprs50 i)) := by
    funext i
    rw [congrFun node50_sources i]
  rw [h]
  exact node50_value args

theorem node51_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs51 i)) node51.formula =
      eval args node51.meaning := by
  intro args
  rfl

theorem node51_sources :
    (fun i => table (node51.sources i)) = sourceExprs51 := by
  funext i
  fin_cases i <;> rfl

theorem node51_local (args : Fin 3 → ℕ) :
    node51.evaluate (fun r => eval args (table r)) = eval args node51.meaning := by
  change eval (fun i => eval args (table (node51.sources i))) node51.formula = _
  have h : (fun i => eval args (table (node51.sources i))) =
      (fun i => eval args (sourceExprs51 i)) := by
    funext i
    rw [congrFun node51_sources i]
  rw [h]
  exact node51_value args

theorem node52_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs52 i)) node52.formula =
      eval args node52.meaning := by
  intro args
  rfl

theorem node52_sources :
    (fun i => table (node52.sources i)) = sourceExprs52 := by
  funext i
  fin_cases i <;> rfl

theorem node52_local (args : Fin 3 → ℕ) :
    node52.evaluate (fun r => eval args (table r)) = eval args node52.meaning := by
  change eval (fun i => eval args (table (node52.sources i))) node52.formula = _
  have h : (fun i => eval args (table (node52.sources i))) =
      (fun i => eval args (sourceExprs52 i)) := by
    funext i
    rw [congrFun node52_sources i]
  rw [h]
  exact node52_value args

theorem node53_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs53 i)) node53.formula =
      eval args node53.meaning := by
  intro args
  rfl

theorem node53_sources :
    (fun i => table (node53.sources i)) = sourceExprs53 := by
  funext i
  fin_cases i <;> rfl

theorem node53_local (args : Fin 3 → ℕ) :
    node53.evaluate (fun r => eval args (table r)) = eval args node53.meaning := by
  change eval (fun i => eval args (table (node53.sources i))) node53.formula = _
  have h : (fun i => eval args (table (node53.sources i))) =
      (fun i => eval args (sourceExprs53 i)) := by
    funext i
    rw [congrFun node53_sources i]
  rw [h]
  exact node53_value args

theorem node54_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs54 i)) node54.formula =
      eval args node54.meaning := by
  intro args
  rfl

theorem node54_sources :
    (fun i => table (node54.sources i)) = sourceExprs54 := by
  funext i
  fin_cases i <;> rfl

theorem node54_local (args : Fin 3 → ℕ) :
    node54.evaluate (fun r => eval args (table r)) = eval args node54.meaning := by
  change eval (fun i => eval args (table (node54.sources i))) node54.formula = _
  have h : (fun i => eval args (table (node54.sources i))) =
      (fun i => eval args (sourceExprs54 i)) := by
    funext i
    rw [congrFun node54_sources i]
  rw [h]
  exact node54_value args

theorem node55_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs55 i)) node55.formula =
      eval args node55.meaning := by
  intro args
  rfl

theorem node55_sources :
    (fun i => table (node55.sources i)) = sourceExprs55 := by
  funext i
  fin_cases i <;> rfl

theorem node55_local (args : Fin 3 → ℕ) :
    node55.evaluate (fun r => eval args (table r)) = eval args node55.meaning := by
  change eval (fun i => eval args (table (node55.sources i))) node55.formula = _
  have h : (fun i => eval args (table (node55.sources i))) =
      (fun i => eval args (sourceExprs55 i)) := by
    funext i
    rw [congrFun node55_sources i]
  rw [h]
  exact node55_value args

theorem node56_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs56 i)) node56.formula =
      eval args node56.meaning := by
  intro args
  rfl

theorem node56_sources :
    (fun i => table (node56.sources i)) = sourceExprs56 := by
  funext i
  fin_cases i <;> rfl

theorem node56_local (args : Fin 3 → ℕ) :
    node56.evaluate (fun r => eval args (table r)) = eval args node56.meaning := by
  change eval (fun i => eval args (table (node56.sources i))) node56.formula = _
  have h : (fun i => eval args (table (node56.sources i))) =
      (fun i => eval args (sourceExprs56 i)) := by
    funext i
    rw [congrFun node56_sources i]
  rw [h]
  exact node56_value args

theorem node57_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs57 i)) node57.formula =
      eval args node57.meaning := by
  intro args
  rfl

theorem node57_sources :
    (fun i => table (node57.sources i)) = sourceExprs57 := by
  funext i
  fin_cases i <;> rfl

theorem node57_local (args : Fin 3 → ℕ) :
    node57.evaluate (fun r => eval args (table r)) = eval args node57.meaning := by
  change eval (fun i => eval args (table (node57.sources i))) node57.formula = _
  have h : (fun i => eval args (table (node57.sources i))) =
      (fun i => eval args (sourceExprs57 i)) := by
    funext i
    rw [congrFun node57_sources i]
  rw [h]
  exact node57_value args

theorem node58_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs58 i)) node58.formula =
      eval args node58.meaning := by
  intro args
  rfl

theorem node58_sources :
    (fun i => table (node58.sources i)) = sourceExprs58 := by
  funext i
  fin_cases i <;> rfl

theorem node58_local (args : Fin 3 → ℕ) :
    node58.evaluate (fun r => eval args (table r)) = eval args node58.meaning := by
  change eval (fun i => eval args (table (node58.sources i))) node58.formula = _
  have h : (fun i => eval args (table (node58.sources i))) =
      (fun i => eval args (sourceExprs58 i)) := by
    funext i
    rw [congrFun node58_sources i]
  rw [h]
  exact node58_value args

theorem node59_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs59 i)) node59.formula =
      eval args node59.meaning := by
  intro args
  rfl

theorem node59_sources :
    (fun i => table (node59.sources i)) = sourceExprs59 := by
  funext i
  fin_cases i <;> rfl

theorem node59_local (args : Fin 3 → ℕ) :
    node59.evaluate (fun r => eval args (table r)) = eval args node59.meaning := by
  change eval (fun i => eval args (table (node59.sources i))) node59.formula = _
  have h : (fun i => eval args (table (node59.sources i))) =
      (fun i => eval args (sourceExprs59 i)) := by
    funext i
    rw [congrFun node59_sources i]
  rw [h]
  exact node59_value args

theorem node60_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs60 i)) node60.formula =
      eval args node60.meaning := by
  intro args
  rfl

theorem node60_sources :
    (fun i => table (node60.sources i)) = sourceExprs60 := by
  funext i
  fin_cases i <;> rfl

theorem node60_local (args : Fin 3 → ℕ) :
    node60.evaluate (fun r => eval args (table r)) = eval args node60.meaning := by
  change eval (fun i => eval args (table (node60.sources i))) node60.formula = _
  have h : (fun i => eval args (table (node60.sources i))) =
      (fun i => eval args (sourceExprs60 i)) := by
    funext i
    rw [congrFun node60_sources i]
  rw [h]
  exact node60_value args

theorem node61_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs61 i)) node61.formula =
      eval args node61.meaning := by
  intro args
  rfl

theorem node61_sources :
    (fun i => table (node61.sources i)) = sourceExprs61 := by
  funext i
  fin_cases i <;> rfl

theorem node61_local (args : Fin 3 → ℕ) :
    node61.evaluate (fun r => eval args (table r)) = eval args node61.meaning := by
  change eval (fun i => eval args (table (node61.sources i))) node61.formula = _
  have h : (fun i => eval args (table (node61.sources i))) =
      (fun i => eval args (sourceExprs61 i)) := by
    funext i
    rw [congrFun node61_sources i]
  rw [h]
  exact node61_value args

theorem node62_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs62 i)) node62.formula =
      eval args node62.meaning := by
  intro args
  rfl

theorem node62_sources :
    (fun i => table (node62.sources i)) = sourceExprs62 := by
  funext i
  fin_cases i <;> rfl

theorem node62_local (args : Fin 3 → ℕ) :
    node62.evaluate (fun r => eval args (table r)) = eval args node62.meaning := by
  change eval (fun i => eval args (table (node62.sources i))) node62.formula = _
  have h : (fun i => eval args (table (node62.sources i))) =
      (fun i => eval args (sourceExprs62 i)) := by
    funext i
    rw [congrFun node62_sources i]
  rw [h]
  exact node62_value args

end SchurFormal.NativeSchedule.Circuit
