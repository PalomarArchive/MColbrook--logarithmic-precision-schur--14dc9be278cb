module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node3_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs3 i)) node3.formula =
      eval args node3.meaning := by
  intro args
  rfl

theorem node3_sources :
    (fun i => table (node3.sources i)) = sourceExprs3 := by
  funext i
  fin_cases i <;> rfl

theorem node3_local (args : Fin 3 → ℕ) :
    node3.evaluate (fun r => eval args (table r)) = eval args node3.meaning := by
  change eval (fun i => eval args (table (node3.sources i))) node3.formula = _
  have h : (fun i => eval args (table (node3.sources i))) =
      (fun i => eval args (sourceExprs3 i)) := by
    funext i
    rw [congrFun node3_sources i]
  rw [h]
  exact node3_value args

theorem node4_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs4 i)) node4.formula =
      eval args node4.meaning := by
  intro args
  rfl

theorem node4_sources :
    (fun i => table (node4.sources i)) = sourceExprs4 := by
  funext i
  fin_cases i <;> rfl

theorem node4_local (args : Fin 3 → ℕ) :
    node4.evaluate (fun r => eval args (table r)) = eval args node4.meaning := by
  change eval (fun i => eval args (table (node4.sources i))) node4.formula = _
  have h : (fun i => eval args (table (node4.sources i))) =
      (fun i => eval args (sourceExprs4 i)) := by
    funext i
    rw [congrFun node4_sources i]
  rw [h]
  exact node4_value args

theorem node5_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs5 i)) node5.formula =
      eval args node5.meaning := by
  intro args
  rfl

theorem node5_sources :
    (fun i => table (node5.sources i)) = sourceExprs5 := by
  funext i
  fin_cases i <;> rfl

theorem node5_local (args : Fin 3 → ℕ) :
    node5.evaluate (fun r => eval args (table r)) = eval args node5.meaning := by
  change eval (fun i => eval args (table (node5.sources i))) node5.formula = _
  have h : (fun i => eval args (table (node5.sources i))) =
      (fun i => eval args (sourceExprs5 i)) := by
    funext i
    rw [congrFun node5_sources i]
  rw [h]
  exact node5_value args

theorem node6_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs6 i)) node6.formula =
      eval args node6.meaning := by
  intro args
  rfl

theorem node6_sources :
    (fun i => table (node6.sources i)) = sourceExprs6 := by
  funext i
  fin_cases i <;> rfl

theorem node6_local (args : Fin 3 → ℕ) :
    node6.evaluate (fun r => eval args (table r)) = eval args node6.meaning := by
  change eval (fun i => eval args (table (node6.sources i))) node6.formula = _
  have h : (fun i => eval args (table (node6.sources i))) =
      (fun i => eval args (sourceExprs6 i)) := by
    funext i
    rw [congrFun node6_sources i]
  rw [h]
  exact node6_value args

theorem node7_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs7 i)) node7.formula =
      eval args node7.meaning := by
  intro args
  rfl

theorem node7_sources :
    (fun i => table (node7.sources i)) = sourceExprs7 := by
  funext i
  fin_cases i <;> rfl

theorem node7_local (args : Fin 3 → ℕ) :
    node7.evaluate (fun r => eval args (table r)) = eval args node7.meaning := by
  change eval (fun i => eval args (table (node7.sources i))) node7.formula = _
  have h : (fun i => eval args (table (node7.sources i))) =
      (fun i => eval args (sourceExprs7 i)) := by
    funext i
    rw [congrFun node7_sources i]
  rw [h]
  exact node7_value args

theorem node8_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs8 i)) node8.formula =
      eval args node8.meaning := by
  intro args
  rfl

theorem node8_sources :
    (fun i => table (node8.sources i)) = sourceExprs8 := by
  funext i
  fin_cases i <;> rfl

theorem node8_local (args : Fin 3 → ℕ) :
    node8.evaluate (fun r => eval args (table r)) = eval args node8.meaning := by
  change eval (fun i => eval args (table (node8.sources i))) node8.formula = _
  have h : (fun i => eval args (table (node8.sources i))) =
      (fun i => eval args (sourceExprs8 i)) := by
    funext i
    rw [congrFun node8_sources i]
  rw [h]
  exact node8_value args

theorem node9_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs9 i)) node9.formula =
      eval args node9.meaning := by
  intro args
  rfl

theorem node9_sources :
    (fun i => table (node9.sources i)) = sourceExprs9 := by
  funext i
  fin_cases i <;> rfl

theorem node9_local (args : Fin 3 → ℕ) :
    node9.evaluate (fun r => eval args (table r)) = eval args node9.meaning := by
  change eval (fun i => eval args (table (node9.sources i))) node9.formula = _
  have h : (fun i => eval args (table (node9.sources i))) =
      (fun i => eval args (sourceExprs9 i)) := by
    funext i
    rw [congrFun node9_sources i]
  rw [h]
  exact node9_value args

theorem node10_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs10 i)) node10.formula =
      eval args node10.meaning := by
  intro args
  rfl

theorem node10_sources :
    (fun i => table (node10.sources i)) = sourceExprs10 := by
  funext i
  fin_cases i <;> rfl

theorem node10_local (args : Fin 3 → ℕ) :
    node10.evaluate (fun r => eval args (table r)) = eval args node10.meaning := by
  change eval (fun i => eval args (table (node10.sources i))) node10.formula = _
  have h : (fun i => eval args (table (node10.sources i))) =
      (fun i => eval args (sourceExprs10 i)) := by
    funext i
    rw [congrFun node10_sources i]
  rw [h]
  exact node10_value args

theorem node11_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs11 i)) node11.formula =
      eval args node11.meaning := by
  intro args
  rfl

theorem node11_sources :
    (fun i => table (node11.sources i)) = sourceExprs11 := by
  funext i
  fin_cases i <;> rfl

theorem node11_local (args : Fin 3 → ℕ) :
    node11.evaluate (fun r => eval args (table r)) = eval args node11.meaning := by
  change eval (fun i => eval args (table (node11.sources i))) node11.formula = _
  have h : (fun i => eval args (table (node11.sources i))) =
      (fun i => eval args (sourceExprs11 i)) := by
    funext i
    rw [congrFun node11_sources i]
  rw [h]
  exact node11_value args

theorem node12_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs12 i)) node12.formula =
      eval args node12.meaning := by
  intro args
  rfl

theorem node12_sources :
    (fun i => table (node12.sources i)) = sourceExprs12 := by
  funext i
  fin_cases i <;> rfl

theorem node12_local (args : Fin 3 → ℕ) :
    node12.evaluate (fun r => eval args (table r)) = eval args node12.meaning := by
  change eval (fun i => eval args (table (node12.sources i))) node12.formula = _
  have h : (fun i => eval args (table (node12.sources i))) =
      (fun i => eval args (sourceExprs12 i)) := by
    funext i
    rw [congrFun node12_sources i]
  rw [h]
  exact node12_value args

theorem node13_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs13 i)) node13.formula =
      eval args node13.meaning := by
  intro args
  rfl

theorem node13_sources :
    (fun i => table (node13.sources i)) = sourceExprs13 := by
  funext i
  fin_cases i <;> rfl

theorem node13_local (args : Fin 3 → ℕ) :
    node13.evaluate (fun r => eval args (table r)) = eval args node13.meaning := by
  change eval (fun i => eval args (table (node13.sources i))) node13.formula = _
  have h : (fun i => eval args (table (node13.sources i))) =
      (fun i => eval args (sourceExprs13 i)) := by
    funext i
    rw [congrFun node13_sources i]
  rw [h]
  exact node13_value args

theorem node14_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs14 i)) node14.formula =
      eval args node14.meaning := by
  intro args
  rfl

theorem node14_sources :
    (fun i => table (node14.sources i)) = sourceExprs14 := by
  funext i
  fin_cases i <;> rfl

theorem node14_local (args : Fin 3 → ℕ) :
    node14.evaluate (fun r => eval args (table r)) = eval args node14.meaning := by
  change eval (fun i => eval args (table (node14.sources i))) node14.formula = _
  have h : (fun i => eval args (table (node14.sources i))) =
      (fun i => eval args (sourceExprs14 i)) := by
    funext i
    rw [congrFun node14_sources i]
  rw [h]
  exact node14_value args

theorem node15_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs15 i)) node15.formula =
      eval args node15.meaning := by
  intro args
  rfl

theorem node15_sources :
    (fun i => table (node15.sources i)) = sourceExprs15 := by
  funext i
  fin_cases i <;> rfl

theorem node15_local (args : Fin 3 → ℕ) :
    node15.evaluate (fun r => eval args (table r)) = eval args node15.meaning := by
  change eval (fun i => eval args (table (node15.sources i))) node15.formula = _
  have h : (fun i => eval args (table (node15.sources i))) =
      (fun i => eval args (sourceExprs15 i)) := by
    funext i
    rw [congrFun node15_sources i]
  rw [h]
  exact node15_value args

theorem node16_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs16 i)) node16.formula =
      eval args node16.meaning := by
  intro args
  rfl

theorem node16_sources :
    (fun i => table (node16.sources i)) = sourceExprs16 := by
  funext i
  fin_cases i <;> rfl

theorem node16_local (args : Fin 3 → ℕ) :
    node16.evaluate (fun r => eval args (table r)) = eval args node16.meaning := by
  change eval (fun i => eval args (table (node16.sources i))) node16.formula = _
  have h : (fun i => eval args (table (node16.sources i))) =
      (fun i => eval args (sourceExprs16 i)) := by
    funext i
    rw [congrFun node16_sources i]
  rw [h]
  exact node16_value args

theorem node17_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs17 i)) node17.formula =
      eval args node17.meaning := by
  intro args
  rfl

theorem node17_sources :
    (fun i => table (node17.sources i)) = sourceExprs17 := by
  funext i
  fin_cases i <;> rfl

theorem node17_local (args : Fin 3 → ℕ) :
    node17.evaluate (fun r => eval args (table r)) = eval args node17.meaning := by
  change eval (fun i => eval args (table (node17.sources i))) node17.formula = _
  have h : (fun i => eval args (table (node17.sources i))) =
      (fun i => eval args (sourceExprs17 i)) := by
    funext i
    rw [congrFun node17_sources i]
  rw [h]
  exact node17_value args

theorem node18_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs18 i)) node18.formula =
      eval args node18.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning15 ≤ eval args meaning16 then 1 else 0 : ℕ) then eval args meaning16 else eval args meaning15) = (if eval args meaning15 ≤ eval args meaning16 then eval args meaning16 else eval args meaning15)
  exact select_flag_value _ _ _ _

theorem node18_sources :
    (fun i => table (node18.sources i)) = sourceExprs18 := by
  funext i
  fin_cases i <;> rfl

theorem node18_local (args : Fin 3 → ℕ) :
    node18.evaluate (fun r => eval args (table r)) = eval args node18.meaning := by
  change eval (fun i => eval args (table (node18.sources i))) node18.formula = _
  have h : (fun i => eval args (table (node18.sources i))) =
      (fun i => eval args (sourceExprs18 i)) := by
    funext i
    rw [congrFun node18_sources i]
  rw [h]
  exact node18_value args

theorem node19_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs19 i)) node19.formula =
      eval args node19.meaning := by
  intro args
  rfl

theorem node19_sources :
    (fun i => table (node19.sources i)) = sourceExprs19 := by
  funext i
  fin_cases i <;> rfl

theorem node19_local (args : Fin 3 → ℕ) :
    node19.evaluate (fun r => eval args (table r)) = eval args node19.meaning := by
  change eval (fun i => eval args (table (node19.sources i))) node19.formula = _
  have h : (fun i => eval args (table (node19.sources i))) =
      (fun i => eval args (sourceExprs19 i)) := by
    funext i
    rw [congrFun node19_sources i]
  rw [h]
  exact node19_value args

theorem node20_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs20 i)) node20.formula =
      eval args node20.meaning := by
  intro args
  rfl

theorem node20_sources :
    (fun i => table (node20.sources i)) = sourceExprs20 := by
  funext i
  fin_cases i <;> rfl

theorem node20_local (args : Fin 3 → ℕ) :
    node20.evaluate (fun r => eval args (table r)) = eval args node20.meaning := by
  change eval (fun i => eval args (table (node20.sources i))) node20.formula = _
  have h : (fun i => eval args (table (node20.sources i))) =
      (fun i => eval args (sourceExprs20 i)) := by
    funext i
    rw [congrFun node20_sources i]
  rw [h]
  exact node20_value args

theorem node21_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs21 i)) node21.formula =
      eval args node21.meaning := by
  intro args
  rfl

theorem node21_sources :
    (fun i => table (node21.sources i)) = sourceExprs21 := by
  funext i
  fin_cases i <;> rfl

theorem node21_local (args : Fin 3 → ℕ) :
    node21.evaluate (fun r => eval args (table r)) = eval args node21.meaning := by
  change eval (fun i => eval args (table (node21.sources i))) node21.formula = _
  have h : (fun i => eval args (table (node21.sources i))) =
      (fun i => eval args (sourceExprs21 i)) := by
    funext i
    rw [congrFun node21_sources i]
  rw [h]
  exact node21_value args

theorem node22_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs22 i)) node22.formula =
      eval args node22.meaning := by
  intro args
  rfl

theorem node22_sources :
    (fun i => table (node22.sources i)) = sourceExprs22 := by
  funext i
  fin_cases i <;> rfl

theorem node22_local (args : Fin 3 → ℕ) :
    node22.evaluate (fun r => eval args (table r)) = eval args node22.meaning := by
  change eval (fun i => eval args (table (node22.sources i))) node22.formula = _
  have h : (fun i => eval args (table (node22.sources i))) =
      (fun i => eval args (sourceExprs22 i)) := by
    funext i
    rw [congrFun node22_sources i]
  rw [h]
  exact node22_value args

theorem node23_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs23 i)) node23.formula =
      eval args node23.meaning := by
  intro args
  rfl

theorem node23_sources :
    (fun i => table (node23.sources i)) = sourceExprs23 := by
  funext i
  fin_cases i <;> rfl

theorem node23_local (args : Fin 3 → ℕ) :
    node23.evaluate (fun r => eval args (table r)) = eval args node23.meaning := by
  change eval (fun i => eval args (table (node23.sources i))) node23.formula = _
  have h : (fun i => eval args (table (node23.sources i))) =
      (fun i => eval args (sourceExprs23 i)) := by
    funext i
    rw [congrFun node23_sources i]
  rw [h]
  exact node23_value args

theorem node24_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs24 i)) node24.formula =
      eval args node24.meaning := by
  intro args
  rfl

theorem node24_sources :
    (fun i => table (node24.sources i)) = sourceExprs24 := by
  funext i
  fin_cases i <;> rfl

theorem node24_local (args : Fin 3 → ℕ) :
    node24.evaluate (fun r => eval args (table r)) = eval args node24.meaning := by
  change eval (fun i => eval args (table (node24.sources i))) node24.formula = _
  have h : (fun i => eval args (table (node24.sources i))) =
      (fun i => eval args (sourceExprs24 i)) := by
    funext i
    rw [congrFun node24_sources i]
  rw [h]
  exact node24_value args

theorem node25_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs25 i)) node25.formula =
      eval args node25.meaning := by
  intro args
  rfl

theorem node25_sources :
    (fun i => table (node25.sources i)) = sourceExprs25 := by
  funext i
  fin_cases i <;> rfl

theorem node25_local (args : Fin 3 → ℕ) :
    node25.evaluate (fun r => eval args (table r)) = eval args node25.meaning := by
  change eval (fun i => eval args (table (node25.sources i))) node25.formula = _
  have h : (fun i => eval args (table (node25.sources i))) =
      (fun i => eval args (sourceExprs25 i)) := by
    funext i
    rw [congrFun node25_sources i]
  rw [h]
  exact node25_value args

theorem node26_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs26 i)) node26.formula =
      eval args node26.meaning := by
  intro args
  rfl

theorem node26_sources :
    (fun i => table (node26.sources i)) = sourceExprs26 := by
  funext i
  fin_cases i <;> rfl

theorem node26_local (args : Fin 3 → ℕ) :
    node26.evaluate (fun r => eval args (table r)) = eval args node26.meaning := by
  change eval (fun i => eval args (table (node26.sources i))) node26.formula = _
  have h : (fun i => eval args (table (node26.sources i))) =
      (fun i => eval args (sourceExprs26 i)) := by
    funext i
    rw [congrFun node26_sources i]
  rw [h]
  exact node26_value args

theorem node27_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs27 i)) node27.formula =
      eval args node27.meaning := by
  intro args
  rfl

theorem node27_sources :
    (fun i => table (node27.sources i)) = sourceExprs27 := by
  funext i
  fin_cases i <;> rfl

theorem node27_local (args : Fin 3 → ℕ) :
    node27.evaluate (fun r => eval args (table r)) = eval args node27.meaning := by
  change eval (fun i => eval args (table (node27.sources i))) node27.formula = _
  have h : (fun i => eval args (table (node27.sources i))) =
      (fun i => eval args (sourceExprs27 i)) := by
    funext i
    rw [congrFun node27_sources i]
  rw [h]
  exact node27_value args

theorem node28_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs28 i)) node28.formula =
      eval args node28.meaning := by
  intro args
  rfl

theorem node28_sources :
    (fun i => table (node28.sources i)) = sourceExprs28 := by
  funext i
  fin_cases i <;> rfl

theorem node28_local (args : Fin 3 → ℕ) :
    node28.evaluate (fun r => eval args (table r)) = eval args node28.meaning := by
  change eval (fun i => eval args (table (node28.sources i))) node28.formula = _
  have h : (fun i => eval args (table (node28.sources i))) =
      (fun i => eval args (sourceExprs28 i)) := by
    funext i
    rw [congrFun node28_sources i]
  rw [h]
  exact node28_value args

theorem node29_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs29 i)) node29.formula =
      eval args node29.meaning := by
  intro args
  rfl

theorem node29_sources :
    (fun i => table (node29.sources i)) = sourceExprs29 := by
  funext i
  fin_cases i <;> rfl

theorem node29_local (args : Fin 3 → ℕ) :
    node29.evaluate (fun r => eval args (table r)) = eval args node29.meaning := by
  change eval (fun i => eval args (table (node29.sources i))) node29.formula = _
  have h : (fun i => eval args (table (node29.sources i))) =
      (fun i => eval args (sourceExprs29 i)) := by
    funext i
    rw [congrFun node29_sources i]
  rw [h]
  exact node29_value args

theorem node30_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs30 i)) node30.formula =
      eval args node30.meaning := by
  intro args
  rfl

theorem node30_sources :
    (fun i => table (node30.sources i)) = sourceExprs30 := by
  funext i
  fin_cases i <;> rfl

theorem node30_local (args : Fin 3 → ℕ) :
    node30.evaluate (fun r => eval args (table r)) = eval args node30.meaning := by
  change eval (fun i => eval args (table (node30.sources i))) node30.formula = _
  have h : (fun i => eval args (table (node30.sources i))) =
      (fun i => eval args (sourceExprs30 i)) := by
    funext i
    rw [congrFun node30_sources i]
  rw [h]
  exact node30_value args

theorem node31_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs31 i)) node31.formula =
      eval args node31.meaning := by
  intro args
  rfl

theorem node31_sources :
    (fun i => table (node31.sources i)) = sourceExprs31 := by
  funext i
  fin_cases i <;> rfl

theorem node31_local (args : Fin 3 → ℕ) :
    node31.evaluate (fun r => eval args (table r)) = eval args node31.meaning := by
  change eval (fun i => eval args (table (node31.sources i))) node31.formula = _
  have h : (fun i => eval args (table (node31.sources i))) =
      (fun i => eval args (sourceExprs31 i)) := by
    funext i
    rw [congrFun node31_sources i]
  rw [h]
  exact node31_value args

theorem node32_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs32 i)) node32.formula =
      eval args node32.meaning := by
  intro args
  rfl

theorem node32_sources :
    (fun i => table (node32.sources i)) = sourceExprs32 := by
  funext i
  fin_cases i <;> rfl

theorem node32_local (args : Fin 3 → ℕ) :
    node32.evaluate (fun r => eval args (table r)) = eval args node32.meaning := by
  change eval (fun i => eval args (table (node32.sources i))) node32.formula = _
  have h : (fun i => eval args (table (node32.sources i))) =
      (fun i => eval args (sourceExprs32 i)) := by
    funext i
    rw [congrFun node32_sources i]
  rw [h]
  exact node32_value args

end SchurFormal.NativeSchedule.Circuit
