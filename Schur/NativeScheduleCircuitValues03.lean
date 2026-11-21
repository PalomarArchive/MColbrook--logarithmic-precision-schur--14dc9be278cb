module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node93_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs93 i)) node93.formula =
      eval args node93.meaning := by
  intro args
  rfl

theorem node93_sources :
    (fun i => table (node93.sources i)) = sourceExprs93 := by
  funext i
  fin_cases i <;> rfl

theorem node93_local (args : Fin 3 → ℕ) :
    node93.evaluate (fun r => eval args (table r)) = eval args node93.meaning := by
  change eval (fun i => eval args (table (node93.sources i))) node93.formula = _
  have h : (fun i => eval args (table (node93.sources i))) =
      (fun i => eval args (sourceExprs93 i)) := by
    funext i
    rw [congrFun node93_sources i]
  rw [h]
  exact node93_value args

theorem node94_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs94 i)) node94.formula =
      eval args node94.meaning := by
  intro args
  rfl

theorem node94_sources :
    (fun i => table (node94.sources i)) = sourceExprs94 := by
  funext i
  fin_cases i <;> rfl

theorem node94_local (args : Fin 3 → ℕ) :
    node94.evaluate (fun r => eval args (table r)) = eval args node94.meaning := by
  change eval (fun i => eval args (table (node94.sources i))) node94.formula = _
  have h : (fun i => eval args (table (node94.sources i))) =
      (fun i => eval args (sourceExprs94 i)) := by
    funext i
    rw [congrFun node94_sources i]
  rw [h]
  exact node94_value args

theorem node95_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs95 i)) node95.formula =
      eval args node95.meaning := by
  intro args
  rfl

theorem node95_sources :
    (fun i => table (node95.sources i)) = sourceExprs95 := by
  funext i
  fin_cases i <;> rfl

theorem node95_local (args : Fin 3 → ℕ) :
    node95.evaluate (fun r => eval args (table r)) = eval args node95.meaning := by
  change eval (fun i => eval args (table (node95.sources i))) node95.formula = _
  have h : (fun i => eval args (table (node95.sources i))) =
      (fun i => eval args (sourceExprs95 i)) := by
    funext i
    rw [congrFun node95_sources i]
  rw [h]
  exact node95_value args

theorem node96_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs96 i)) node96.formula =
      eval args node96.meaning := by
  intro args
  rfl

theorem node96_sources :
    (fun i => table (node96.sources i)) = sourceExprs96 := by
  funext i
  fin_cases i <;> rfl

theorem node96_local (args : Fin 3 → ℕ) :
    node96.evaluate (fun r => eval args (table r)) = eval args node96.meaning := by
  change eval (fun i => eval args (table (node96.sources i))) node96.formula = _
  have h : (fun i => eval args (table (node96.sources i))) =
      (fun i => eval args (sourceExprs96 i)) := by
    funext i
    rw [congrFun node96_sources i]
  rw [h]
  exact node96_value args

theorem node97_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs97 i)) node97.formula =
      eval args node97.meaning := by
  intro args
  rfl

theorem node97_sources :
    (fun i => table (node97.sources i)) = sourceExprs97 := by
  funext i
  fin_cases i <;> rfl

theorem node97_local (args : Fin 3 → ℕ) :
    node97.evaluate (fun r => eval args (table r)) = eval args node97.meaning := by
  change eval (fun i => eval args (table (node97.sources i))) node97.formula = _
  have h : (fun i => eval args (table (node97.sources i))) =
      (fun i => eval args (sourceExprs97 i)) := by
    funext i
    rw [congrFun node97_sources i]
  rw [h]
  exact node97_value args

theorem node98_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs98 i)) node98.formula =
      eval args node98.meaning := by
  intro args
  rfl

theorem node98_sources :
    (fun i => table (node98.sources i)) = sourceExprs98 := by
  funext i
  fin_cases i <;> rfl

theorem node98_local (args : Fin 3 → ℕ) :
    node98.evaluate (fun r => eval args (table r)) = eval args node98.meaning := by
  change eval (fun i => eval args (table (node98.sources i))) node98.formula = _
  have h : (fun i => eval args (table (node98.sources i))) =
      (fun i => eval args (sourceExprs98 i)) := by
    funext i
    rw [congrFun node98_sources i]
  rw [h]
  exact node98_value args

theorem node99_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs99 i)) node99.formula =
      eval args node99.meaning := by
  intro args
  rfl

theorem node99_sources :
    (fun i => table (node99.sources i)) = sourceExprs99 := by
  funext i
  fin_cases i <;> rfl

theorem node99_local (args : Fin 3 → ℕ) :
    node99.evaluate (fun r => eval args (table r)) = eval args node99.meaning := by
  change eval (fun i => eval args (table (node99.sources i))) node99.formula = _
  have h : (fun i => eval args (table (node99.sources i))) =
      (fun i => eval args (sourceExprs99 i)) := by
    funext i
    rw [congrFun node99_sources i]
  rw [h]
  exact node99_value args

theorem node100_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs100 i)) node100.formula =
      eval args node100.meaning := by
  intro args
  rfl

theorem node100_sources :
    (fun i => table (node100.sources i)) = sourceExprs100 := by
  funext i
  fin_cases i <;> rfl

theorem node100_local (args : Fin 3 → ℕ) :
    node100.evaluate (fun r => eval args (table r)) = eval args node100.meaning := by
  change eval (fun i => eval args (table (node100.sources i))) node100.formula = _
  have h : (fun i => eval args (table (node100.sources i))) =
      (fun i => eval args (sourceExprs100 i)) := by
    funext i
    rw [congrFun node100_sources i]
  rw [h]
  exact node100_value args

theorem node101_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs101 i)) node101.formula =
      eval args node101.meaning := by
  intro args
  rfl

theorem node101_sources :
    (fun i => table (node101.sources i)) = sourceExprs101 := by
  funext i
  fin_cases i <;> rfl

theorem node101_local (args : Fin 3 → ℕ) :
    node101.evaluate (fun r => eval args (table r)) = eval args node101.meaning := by
  change eval (fun i => eval args (table (node101.sources i))) node101.formula = _
  have h : (fun i => eval args (table (node101.sources i))) =
      (fun i => eval args (sourceExprs101 i)) := by
    funext i
    rw [congrFun node101_sources i]
  rw [h]
  exact node101_value args

theorem node102_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs102 i)) node102.formula =
      eval args node102.meaning := by
  intro args
  rfl

theorem node102_sources :
    (fun i => table (node102.sources i)) = sourceExprs102 := by
  funext i
  fin_cases i <;> rfl

theorem node102_local (args : Fin 3 → ℕ) :
    node102.evaluate (fun r => eval args (table r)) = eval args node102.meaning := by
  change eval (fun i => eval args (table (node102.sources i))) node102.formula = _
  have h : (fun i => eval args (table (node102.sources i))) =
      (fun i => eval args (sourceExprs102 i)) := by
    funext i
    rw [congrFun node102_sources i]
  rw [h]
  exact node102_value args

theorem node103_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs103 i)) node103.formula =
      eval args node103.meaning := by
  intro args
  rfl

theorem node103_sources :
    (fun i => table (node103.sources i)) = sourceExprs103 := by
  funext i
  fin_cases i <;> rfl

theorem node103_local (args : Fin 3 → ℕ) :
    node103.evaluate (fun r => eval args (table r)) = eval args node103.meaning := by
  change eval (fun i => eval args (table (node103.sources i))) node103.formula = _
  have h : (fun i => eval args (table (node103.sources i))) =
      (fun i => eval args (sourceExprs103 i)) := by
    funext i
    rw [congrFun node103_sources i]
  rw [h]
  exact node103_value args

theorem node104_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs104 i)) node104.formula =
      eval args node104.meaning := by
  intro args
  rfl

theorem node104_sources :
    (fun i => table (node104.sources i)) = sourceExprs104 := by
  funext i
  fin_cases i <;> rfl

theorem node104_local (args : Fin 3 → ℕ) :
    node104.evaluate (fun r => eval args (table r)) = eval args node104.meaning := by
  change eval (fun i => eval args (table (node104.sources i))) node104.formula = _
  have h : (fun i => eval args (table (node104.sources i))) =
      (fun i => eval args (sourceExprs104 i)) := by
    funext i
    rw [congrFun node104_sources i]
  rw [h]
  exact node104_value args

theorem node105_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs105 i)) node105.formula =
      eval args node105.meaning := by
  intro args
  rfl

theorem node105_sources :
    (fun i => table (node105.sources i)) = sourceExprs105 := by
  funext i
  fin_cases i <;> rfl

theorem node105_local (args : Fin 3 → ℕ) :
    node105.evaluate (fun r => eval args (table r)) = eval args node105.meaning := by
  change eval (fun i => eval args (table (node105.sources i))) node105.formula = _
  have h : (fun i => eval args (table (node105.sources i))) =
      (fun i => eval args (sourceExprs105 i)) := by
    funext i
    rw [congrFun node105_sources i]
  rw [h]
  exact node105_value args

theorem node106_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs106 i)) node106.formula =
      eval args node106.meaning := by
  intro args
  rfl

theorem node106_sources :
    (fun i => table (node106.sources i)) = sourceExprs106 := by
  funext i
  fin_cases i <;> rfl

theorem node106_local (args : Fin 3 → ℕ) :
    node106.evaluate (fun r => eval args (table r)) = eval args node106.meaning := by
  change eval (fun i => eval args (table (node106.sources i))) node106.formula = _
  have h : (fun i => eval args (table (node106.sources i))) =
      (fun i => eval args (sourceExprs106 i)) := by
    funext i
    rw [congrFun node106_sources i]
  rw [h]
  exact node106_value args

theorem node107_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs107 i)) node107.formula =
      eval args node107.meaning := by
  intro args
  rfl

theorem node107_sources :
    (fun i => table (node107.sources i)) = sourceExprs107 := by
  funext i
  fin_cases i <;> rfl

theorem node107_local (args : Fin 3 → ℕ) :
    node107.evaluate (fun r => eval args (table r)) = eval args node107.meaning := by
  change eval (fun i => eval args (table (node107.sources i))) node107.formula = _
  have h : (fun i => eval args (table (node107.sources i))) =
      (fun i => eval args (sourceExprs107 i)) := by
    funext i
    rw [congrFun node107_sources i]
  rw [h]
  exact node107_value args

theorem node108_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs108 i)) node108.formula =
      eval args node108.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning105 ≤ eval args meaning106 then 1 else 0 : ℕ) then eval args meaning99 else eval args meaning103) = (if eval args meaning105 ≤ eval args meaning106 then eval args meaning99 else eval args meaning103)
  exact select_flag_value _ _ _ _

theorem node108_sources :
    (fun i => table (node108.sources i)) = sourceExprs108 := by
  funext i
  fin_cases i <;> rfl

theorem node108_local (args : Fin 3 → ℕ) :
    node108.evaluate (fun r => eval args (table r)) = eval args node108.meaning := by
  change eval (fun i => eval args (table (node108.sources i))) node108.formula = _
  have h : (fun i => eval args (table (node108.sources i))) =
      (fun i => eval args (sourceExprs108 i)) := by
    funext i
    rw [congrFun node108_sources i]
  rw [h]
  exact node108_value args

theorem node109_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs109 i)) node109.formula =
      eval args node109.meaning := by
  intro args
  rfl

theorem node109_sources :
    (fun i => table (node109.sources i)) = sourceExprs109 := by
  funext i
  fin_cases i <;> rfl

theorem node109_local (args : Fin 3 → ℕ) :
    node109.evaluate (fun r => eval args (table r)) = eval args node109.meaning := by
  change eval (fun i => eval args (table (node109.sources i))) node109.formula = _
  have h : (fun i => eval args (table (node109.sources i))) =
      (fun i => eval args (sourceExprs109 i)) := by
    funext i
    rw [congrFun node109_sources i]
  rw [h]
  exact node109_value args

theorem node110_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs110 i)) node110.formula =
      eval args node110.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning105 ≤ eval args meaning106 then 1 else 0 : ℕ) then eval args meaning100 else eval args meaning104) = (if eval args meaning105 ≤ eval args meaning106 then eval args meaning100 else eval args meaning104)
  exact select_flag_value _ _ _ _

theorem node110_sources :
    (fun i => table (node110.sources i)) = sourceExprs110 := by
  funext i
  fin_cases i <;> rfl

theorem node110_local (args : Fin 3 → ℕ) :
    node110.evaluate (fun r => eval args (table r)) = eval args node110.meaning := by
  change eval (fun i => eval args (table (node110.sources i))) node110.formula = _
  have h : (fun i => eval args (table (node110.sources i))) =
      (fun i => eval args (sourceExprs110 i)) := by
    funext i
    rw [congrFun node110_sources i]
  rw [h]
  exact node110_value args

theorem node111_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs111 i)) node111.formula =
      eval args node111.meaning := by
  intro args
  rfl

theorem node111_sources :
    (fun i => table (node111.sources i)) = sourceExprs111 := by
  funext i
  fin_cases i <;> rfl

theorem node111_local (args : Fin 3 → ℕ) :
    node111.evaluate (fun r => eval args (table r)) = eval args node111.meaning := by
  change eval (fun i => eval args (table (node111.sources i))) node111.formula = _
  have h : (fun i => eval args (table (node111.sources i))) =
      (fun i => eval args (sourceExprs111 i)) := by
    funext i
    rw [congrFun node111_sources i]
  rw [h]
  exact node111_value args

theorem node112_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs112 i)) node112.formula =
      eval args node112.meaning := by
  intro args
  rfl

theorem node112_sources :
    (fun i => table (node112.sources i)) = sourceExprs112 := by
  funext i
  fin_cases i <;> rfl

theorem node112_local (args : Fin 3 → ℕ) :
    node112.evaluate (fun r => eval args (table r)) = eval args node112.meaning := by
  change eval (fun i => eval args (table (node112.sources i))) node112.formula = _
  have h : (fun i => eval args (table (node112.sources i))) =
      (fun i => eval args (sourceExprs112 i)) := by
    funext i
    rw [congrFun node112_sources i]
  rw [h]
  exact node112_value args

theorem node113_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs113 i)) node113.formula =
      eval args node113.meaning := by
  intro args
  rfl

theorem node113_sources :
    (fun i => table (node113.sources i)) = sourceExprs113 := by
  funext i
  fin_cases i <;> rfl

theorem node113_local (args : Fin 3 → ℕ) :
    node113.evaluate (fun r => eval args (table r)) = eval args node113.meaning := by
  change eval (fun i => eval args (table (node113.sources i))) node113.formula = _
  have h : (fun i => eval args (table (node113.sources i))) =
      (fun i => eval args (sourceExprs113 i)) := by
    funext i
    rw [congrFun node113_sources i]
  rw [h]
  exact node113_value args

theorem node114_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs114 i)) node114.formula =
      eval args node114.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning111 ≤ eval args meaning112 then 1 else 0 : ℕ) then eval args meaning7 else eval args meaning108) = (if eval args meaning111 ≤ eval args meaning112 then eval args meaning7 else eval args meaning108)
  exact select_flag_value _ _ _ _

theorem node114_sources :
    (fun i => table (node114.sources i)) = sourceExprs114 := by
  funext i
  fin_cases i <;> rfl

theorem node114_local (args : Fin 3 → ℕ) :
    node114.evaluate (fun r => eval args (table r)) = eval args node114.meaning := by
  change eval (fun i => eval args (table (node114.sources i))) node114.formula = _
  have h : (fun i => eval args (table (node114.sources i))) =
      (fun i => eval args (sourceExprs114 i)) := by
    funext i
    rw [congrFun node114_sources i]
  rw [h]
  exact node114_value args

theorem node115_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs115 i)) node115.formula =
      eval args node115.meaning := by
  intro args
  rfl

theorem node115_sources :
    (fun i => table (node115.sources i)) = sourceExprs115 := by
  funext i
  fin_cases i <;> rfl

theorem node115_local (args : Fin 3 → ℕ) :
    node115.evaluate (fun r => eval args (table r)) = eval args node115.meaning := by
  change eval (fun i => eval args (table (node115.sources i))) node115.formula = _
  have h : (fun i => eval args (table (node115.sources i))) =
      (fun i => eval args (sourceExprs115 i)) := by
    funext i
    rw [congrFun node115_sources i]
  rw [h]
  exact node115_value args

theorem node116_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs116 i)) node116.formula =
      eval args node116.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning111 ≤ eval args meaning112 then 1 else 0 : ℕ) then eval args meaning96 else eval args meaning110) = (if eval args meaning111 ≤ eval args meaning112 then eval args meaning96 else eval args meaning110)
  exact select_flag_value _ _ _ _

theorem node116_sources :
    (fun i => table (node116.sources i)) = sourceExprs116 := by
  funext i
  fin_cases i <;> rfl

theorem node116_local (args : Fin 3 → ℕ) :
    node116.evaluate (fun r => eval args (table r)) = eval args node116.meaning := by
  change eval (fun i => eval args (table (node116.sources i))) node116.formula = _
  have h : (fun i => eval args (table (node116.sources i))) =
      (fun i => eval args (sourceExprs116 i)) := by
    funext i
    rw [congrFun node116_sources i]
  rw [h]
  exact node116_value args

theorem node117_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs117 i)) node117.formula =
      eval args node117.meaning := by
  intro args
  rfl

theorem node117_sources :
    (fun i => table (node117.sources i)) = sourceExprs117 := by
  funext i
  fin_cases i <;> rfl

theorem node117_local (args : Fin 3 → ℕ) :
    node117.evaluate (fun r => eval args (table r)) = eval args node117.meaning := by
  change eval (fun i => eval args (table (node117.sources i))) node117.formula = _
  have h : (fun i => eval args (table (node117.sources i))) =
      (fun i => eval args (sourceExprs117 i)) := by
    funext i
    rw [congrFun node117_sources i]
  rw [h]
  exact node117_value args

theorem node118_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs118 i)) node118.formula =
      eval args node118.meaning := by
  intro args
  rfl

theorem node118_sources :
    (fun i => table (node118.sources i)) = sourceExprs118 := by
  funext i
  fin_cases i <;> rfl

theorem node118_local (args : Fin 3 → ℕ) :
    node118.evaluate (fun r => eval args (table r)) = eval args node118.meaning := by
  change eval (fun i => eval args (table (node118.sources i))) node118.formula = _
  have h : (fun i => eval args (table (node118.sources i))) =
      (fun i => eval args (sourceExprs118 i)) := by
    funext i
    rw [congrFun node118_sources i]
  rw [h]
  exact node118_value args

theorem node119_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs119 i)) node119.formula =
      eval args node119.meaning := by
  intro args
  rfl

theorem node119_sources :
    (fun i => table (node119.sources i)) = sourceExprs119 := by
  funext i
  fin_cases i <;> rfl

theorem node119_local (args : Fin 3 → ℕ) :
    node119.evaluate (fun r => eval args (table r)) = eval args node119.meaning := by
  change eval (fun i => eval args (table (node119.sources i))) node119.formula = _
  have h : (fun i => eval args (table (node119.sources i))) =
      (fun i => eval args (sourceExprs119 i)) := by
    funext i
    rw [congrFun node119_sources i]
  rw [h]
  exact node119_value args

theorem node120_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs120 i)) node120.formula =
      eval args node120.meaning := by
  intro args
  rfl

theorem node120_sources :
    (fun i => table (node120.sources i)) = sourceExprs120 := by
  funext i
  fin_cases i <;> rfl

theorem node120_local (args : Fin 3 → ℕ) :
    node120.evaluate (fun r => eval args (table r)) = eval args node120.meaning := by
  change eval (fun i => eval args (table (node120.sources i))) node120.formula = _
  have h : (fun i => eval args (table (node120.sources i))) =
      (fun i => eval args (sourceExprs120 i)) := by
    funext i
    rw [congrFun node120_sources i]
  rw [h]
  exact node120_value args

theorem node121_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs121 i)) node121.formula =
      eval args node121.meaning := by
  intro args
  rfl

theorem node121_sources :
    (fun i => table (node121.sources i)) = sourceExprs121 := by
  funext i
  fin_cases i <;> rfl

theorem node121_local (args : Fin 3 → ℕ) :
    node121.evaluate (fun r => eval args (table r)) = eval args node121.meaning := by
  change eval (fun i => eval args (table (node121.sources i))) node121.formula = _
  have h : (fun i => eval args (table (node121.sources i))) =
      (fun i => eval args (sourceExprs121 i)) := by
    funext i
    rw [congrFun node121_sources i]
  rw [h]
  exact node121_value args

theorem node122_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs122 i)) node122.formula =
      eval args node122.meaning := by
  intro args
  rfl

theorem node122_sources :
    (fun i => table (node122.sources i)) = sourceExprs122 := by
  funext i
  fin_cases i <;> rfl

theorem node122_local (args : Fin 3 → ℕ) :
    node122.evaluate (fun r => eval args (table r)) = eval args node122.meaning := by
  change eval (fun i => eval args (table (node122.sources i))) node122.formula = _
  have h : (fun i => eval args (table (node122.sources i))) =
      (fun i => eval args (sourceExprs122 i)) := by
    funext i
    rw [congrFun node122_sources i]
  rw [h]
  exact node122_value args

end SchurFormal.NativeSchedule.Circuit
