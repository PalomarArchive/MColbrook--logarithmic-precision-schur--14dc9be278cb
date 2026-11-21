module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node123_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs123 i)) node123.formula =
      eval args node123.meaning := by
  intro args
  rfl

theorem node123_sources :
    (fun i => table (node123.sources i)) = sourceExprs123 := by
  funext i
  fin_cases i <;> rfl

theorem node123_local (args : Fin 3 → ℕ) :
    node123.evaluate (fun r => eval args (table r)) = eval args node123.meaning := by
  change eval (fun i => eval args (table (node123.sources i))) node123.formula = _
  have h : (fun i => eval args (table (node123.sources i))) =
      (fun i => eval args (sourceExprs123 i)) := by
    funext i
    rw [congrFun node123_sources i]
  rw [h]
  exact node123_value args

theorem node124_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs124 i)) node124.formula =
      eval args node124.meaning := by
  intro args
  rfl

theorem node124_sources :
    (fun i => table (node124.sources i)) = sourceExprs124 := by
  funext i
  fin_cases i <;> rfl

theorem node124_local (args : Fin 3 → ℕ) :
    node124.evaluate (fun r => eval args (table r)) = eval args node124.meaning := by
  change eval (fun i => eval args (table (node124.sources i))) node124.formula = _
  have h : (fun i => eval args (table (node124.sources i))) =
      (fun i => eval args (sourceExprs124 i)) := by
    funext i
    rw [congrFun node124_sources i]
  rw [h]
  exact node124_value args

theorem node125_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs125 i)) node125.formula =
      eval args node125.meaning := by
  intro args
  rfl

theorem node125_sources :
    (fun i => table (node125.sources i)) = sourceExprs125 := by
  funext i
  fin_cases i <;> rfl

theorem node125_local (args : Fin 3 → ℕ) :
    node125.evaluate (fun r => eval args (table r)) = eval args node125.meaning := by
  change eval (fun i => eval args (table (node125.sources i))) node125.formula = _
  have h : (fun i => eval args (table (node125.sources i))) =
      (fun i => eval args (sourceExprs125 i)) := by
    funext i
    rw [congrFun node125_sources i]
  rw [h]
  exact node125_value args

theorem node126_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs126 i)) node126.formula =
      eval args node126.meaning := by
  intro args
  rfl

theorem node126_sources :
    (fun i => table (node126.sources i)) = sourceExprs126 := by
  funext i
  fin_cases i <;> rfl

theorem node126_local (args : Fin 3 → ℕ) :
    node126.evaluate (fun r => eval args (table r)) = eval args node126.meaning := by
  change eval (fun i => eval args (table (node126.sources i))) node126.formula = _
  have h : (fun i => eval args (table (node126.sources i))) =
      (fun i => eval args (sourceExprs126 i)) := by
    funext i
    rw [congrFun node126_sources i]
  rw [h]
  exact node126_value args

theorem node127_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs127 i)) node127.formula =
      eval args node127.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning124 ≤ eval args meaning125 then 1 else 0 : ℕ) then eval args meaning117 else eval args meaning122) = (if eval args meaning124 ≤ eval args meaning125 then eval args meaning117 else eval args meaning122)
  exact select_flag_value _ _ _ _

theorem node127_sources :
    (fun i => table (node127.sources i)) = sourceExprs127 := by
  funext i
  fin_cases i <;> rfl

theorem node127_local (args : Fin 3 → ℕ) :
    node127.evaluate (fun r => eval args (table r)) = eval args node127.meaning := by
  change eval (fun i => eval args (table (node127.sources i))) node127.formula = _
  have h : (fun i => eval args (table (node127.sources i))) =
      (fun i => eval args (sourceExprs127 i)) := by
    funext i
    rw [congrFun node127_sources i]
  rw [h]
  exact node127_value args

theorem node128_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs128 i)) node128.formula =
      eval args node128.meaning := by
  intro args
  rfl

theorem node128_sources :
    (fun i => table (node128.sources i)) = sourceExprs128 := by
  funext i
  fin_cases i <;> rfl

theorem node128_local (args : Fin 3 → ℕ) :
    node128.evaluate (fun r => eval args (table r)) = eval args node128.meaning := by
  change eval (fun i => eval args (table (node128.sources i))) node128.formula = _
  have h : (fun i => eval args (table (node128.sources i))) =
      (fun i => eval args (sourceExprs128 i)) := by
    funext i
    rw [congrFun node128_sources i]
  rw [h]
  exact node128_value args

theorem node129_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs129 i)) node129.formula =
      eval args node129.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning124 ≤ eval args meaning125 then 1 else 0 : ℕ) then eval args meaning118 else eval args meaning123) = (if eval args meaning124 ≤ eval args meaning125 then eval args meaning118 else eval args meaning123)
  exact select_flag_value _ _ _ _

theorem node129_sources :
    (fun i => table (node129.sources i)) = sourceExprs129 := by
  funext i
  fin_cases i <;> rfl

theorem node129_local (args : Fin 3 → ℕ) :
    node129.evaluate (fun r => eval args (table r)) = eval args node129.meaning := by
  change eval (fun i => eval args (table (node129.sources i))) node129.formula = _
  have h : (fun i => eval args (table (node129.sources i))) =
      (fun i => eval args (sourceExprs129 i)) := by
    funext i
    rw [congrFun node129_sources i]
  rw [h]
  exact node129_value args

theorem node130_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs130 i)) node130.formula =
      eval args node130.meaning := by
  intro args
  rfl

theorem node130_sources :
    (fun i => table (node130.sources i)) = sourceExprs130 := by
  funext i
  fin_cases i <;> rfl

theorem node130_local (args : Fin 3 → ℕ) :
    node130.evaluate (fun r => eval args (table r)) = eval args node130.meaning := by
  change eval (fun i => eval args (table (node130.sources i))) node130.formula = _
  have h : (fun i => eval args (table (node130.sources i))) =
      (fun i => eval args (sourceExprs130 i)) := by
    funext i
    rw [congrFun node130_sources i]
  rw [h]
  exact node130_value args

theorem node131_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs131 i)) node131.formula =
      eval args node131.meaning := by
  intro args
  rfl

theorem node131_sources :
    (fun i => table (node131.sources i)) = sourceExprs131 := by
  funext i
  fin_cases i <;> rfl

theorem node131_local (args : Fin 3 → ℕ) :
    node131.evaluate (fun r => eval args (table r)) = eval args node131.meaning := by
  change eval (fun i => eval args (table (node131.sources i))) node131.formula = _
  have h : (fun i => eval args (table (node131.sources i))) =
      (fun i => eval args (sourceExprs131 i)) := by
    funext i
    rw [congrFun node131_sources i]
  rw [h]
  exact node131_value args

theorem node132_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs132 i)) node132.formula =
      eval args node132.meaning := by
  intro args
  rfl

theorem node132_sources :
    (fun i => table (node132.sources i)) = sourceExprs132 := by
  funext i
  fin_cases i <;> rfl

theorem node132_local (args : Fin 3 → ℕ) :
    node132.evaluate (fun r => eval args (table r)) = eval args node132.meaning := by
  change eval (fun i => eval args (table (node132.sources i))) node132.formula = _
  have h : (fun i => eval args (table (node132.sources i))) =
      (fun i => eval args (sourceExprs132 i)) := by
    funext i
    rw [congrFun node132_sources i]
  rw [h]
  exact node132_value args

theorem node133_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs133 i)) node133.formula =
      eval args node133.meaning := by
  intro args
  rfl

theorem node133_sources :
    (fun i => table (node133.sources i)) = sourceExprs133 := by
  funext i
  fin_cases i <;> rfl

theorem node133_local (args : Fin 3 → ℕ) :
    node133.evaluate (fun r => eval args (table r)) = eval args node133.meaning := by
  change eval (fun i => eval args (table (node133.sources i))) node133.formula = _
  have h : (fun i => eval args (table (node133.sources i))) =
      (fun i => eval args (sourceExprs133 i)) := by
    funext i
    rw [congrFun node133_sources i]
  rw [h]
  exact node133_value args

theorem node134_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs134 i)) node134.formula =
      eval args node134.meaning := by
  intro args
  rfl

theorem node134_sources :
    (fun i => table (node134.sources i)) = sourceExprs134 := by
  funext i
  fin_cases i <;> rfl

theorem node134_local (args : Fin 3 → ℕ) :
    node134.evaluate (fun r => eval args (table r)) = eval args node134.meaning := by
  change eval (fun i => eval args (table (node134.sources i))) node134.formula = _
  have h : (fun i => eval args (table (node134.sources i))) =
      (fun i => eval args (sourceExprs134 i)) := by
    funext i
    rw [congrFun node134_sources i]
  rw [h]
  exact node134_value args

theorem node135_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs135 i)) node135.formula =
      eval args node135.meaning := by
  intro args
  rfl

theorem node135_sources :
    (fun i => table (node135.sources i)) = sourceExprs135 := by
  funext i
  fin_cases i <;> rfl

theorem node135_local (args : Fin 3 → ℕ) :
    node135.evaluate (fun r => eval args (table r)) = eval args node135.meaning := by
  change eval (fun i => eval args (table (node135.sources i))) node135.formula = _
  have h : (fun i => eval args (table (node135.sources i))) =
      (fun i => eval args (sourceExprs135 i)) := by
    funext i
    rw [congrFun node135_sources i]
  rw [h]
  exact node135_value args

theorem node136_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs136 i)) node136.formula =
      eval args node136.meaning := by
  intro args
  rfl

theorem node136_sources :
    (fun i => table (node136.sources i)) = sourceExprs136 := by
  funext i
  fin_cases i <;> rfl

theorem node136_local (args : Fin 3 → ℕ) :
    node136.evaluate (fun r => eval args (table r)) = eval args node136.meaning := by
  change eval (fun i => eval args (table (node136.sources i))) node136.formula = _
  have h : (fun i => eval args (table (node136.sources i))) =
      (fun i => eval args (sourceExprs136 i)) := by
    funext i
    rw [congrFun node136_sources i]
  rw [h]
  exact node136_value args

theorem node137_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs137 i)) node137.formula =
      eval args node137.meaning := by
  intro args
  rfl

theorem node137_sources :
    (fun i => table (node137.sources i)) = sourceExprs137 := by
  funext i
  fin_cases i <;> rfl

theorem node137_local (args : Fin 3 → ℕ) :
    node137.evaluate (fun r => eval args (table r)) = eval args node137.meaning := by
  change eval (fun i => eval args (table (node137.sources i))) node137.formula = _
  have h : (fun i => eval args (table (node137.sources i))) =
      (fun i => eval args (sourceExprs137 i)) := by
    funext i
    rw [congrFun node137_sources i]
  rw [h]
  exact node137_value args

theorem node138_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs138 i)) node138.formula =
      eval args node138.meaning := by
  intro args
  rfl

theorem node138_sources :
    (fun i => table (node138.sources i)) = sourceExprs138 := by
  funext i
  fin_cases i <;> rfl

theorem node138_local (args : Fin 3 → ℕ) :
    node138.evaluate (fun r => eval args (table r)) = eval args node138.meaning := by
  change eval (fun i => eval args (table (node138.sources i))) node138.formula = _
  have h : (fun i => eval args (table (node138.sources i))) =
      (fun i => eval args (sourceExprs138 i)) := by
    funext i
    rw [congrFun node138_sources i]
  rw [h]
  exact node138_value args

theorem node139_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs139 i)) node139.formula =
      eval args node139.meaning := by
  intro args
  rfl

theorem node139_sources :
    (fun i => table (node139.sources i)) = sourceExprs139 := by
  funext i
  fin_cases i <;> rfl

theorem node139_local (args : Fin 3 → ℕ) :
    node139.evaluate (fun r => eval args (table r)) = eval args node139.meaning := by
  change eval (fun i => eval args (table (node139.sources i))) node139.formula = _
  have h : (fun i => eval args (table (node139.sources i))) =
      (fun i => eval args (sourceExprs139 i)) := by
    funext i
    rw [congrFun node139_sources i]
  rw [h]
  exact node139_value args

theorem node140_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs140 i)) node140.formula =
      eval args node140.meaning := by
  intro args
  rfl

theorem node140_sources :
    (fun i => table (node140.sources i)) = sourceExprs140 := by
  funext i
  fin_cases i <;> rfl

theorem node140_local (args : Fin 3 → ℕ) :
    node140.evaluate (fun r => eval args (table r)) = eval args node140.meaning := by
  change eval (fun i => eval args (table (node140.sources i))) node140.formula = _
  have h : (fun i => eval args (table (node140.sources i))) =
      (fun i => eval args (sourceExprs140 i)) := by
    funext i
    rw [congrFun node140_sources i]
  rw [h]
  exact node140_value args

theorem node141_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs141 i)) node141.formula =
      eval args node141.meaning := by
  intro args
  rfl

theorem node141_sources :
    (fun i => table (node141.sources i)) = sourceExprs141 := by
  funext i
  fin_cases i <;> rfl

theorem node141_local (args : Fin 3 → ℕ) :
    node141.evaluate (fun r => eval args (table r)) = eval args node141.meaning := by
  change eval (fun i => eval args (table (node141.sources i))) node141.formula = _
  have h : (fun i => eval args (table (node141.sources i))) =
      (fun i => eval args (sourceExprs141 i)) := by
    funext i
    rw [congrFun node141_sources i]
  rw [h]
  exact node141_value args

theorem node142_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs142 i)) node142.formula =
      eval args node142.meaning := by
  intro args
  rfl

theorem node142_sources :
    (fun i => table (node142.sources i)) = sourceExprs142 := by
  funext i
  fin_cases i <;> rfl

theorem node142_local (args : Fin 3 → ℕ) :
    node142.evaluate (fun r => eval args (table r)) = eval args node142.meaning := by
  change eval (fun i => eval args (table (node142.sources i))) node142.formula = _
  have h : (fun i => eval args (table (node142.sources i))) =
      (fun i => eval args (sourceExprs142 i)) := by
    funext i
    rw [congrFun node142_sources i]
  rw [h]
  exact node142_value args

theorem node143_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs143 i)) node143.formula =
      eval args node143.meaning := by
  intro args
  rfl

theorem node143_sources :
    (fun i => table (node143.sources i)) = sourceExprs143 := by
  funext i
  fin_cases i <;> rfl

theorem node143_local (args : Fin 3 → ℕ) :
    node143.evaluate (fun r => eval args (table r)) = eval args node143.meaning := by
  change eval (fun i => eval args (table (node143.sources i))) node143.formula = _
  have h : (fun i => eval args (table (node143.sources i))) =
      (fun i => eval args (sourceExprs143 i)) := by
    funext i
    rw [congrFun node143_sources i]
  rw [h]
  exact node143_value args

theorem node144_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs144 i)) node144.formula =
      eval args node144.meaning := by
  intro args
  rfl

theorem node144_sources :
    (fun i => table (node144.sources i)) = sourceExprs144 := by
  funext i
  fin_cases i <;> rfl

theorem node144_local (args : Fin 3 → ℕ) :
    node144.evaluate (fun r => eval args (table r)) = eval args node144.meaning := by
  change eval (fun i => eval args (table (node144.sources i))) node144.formula = _
  have h : (fun i => eval args (table (node144.sources i))) =
      (fun i => eval args (sourceExprs144 i)) := by
    funext i
    rw [congrFun node144_sources i]
  rw [h]
  exact node144_value args

theorem node145_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs145 i)) node145.formula =
      eval args node145.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning142 ≤ eval args meaning143 then 1 else 0 : ℕ) then eval args meaning29 else eval args meaning140) = (if eval args meaning142 ≤ eval args meaning143 then eval args meaning29 else eval args meaning140)
  exact select_flag_value _ _ _ _

theorem node145_sources :
    (fun i => table (node145.sources i)) = sourceExprs145 := by
  funext i
  fin_cases i <;> rfl

theorem node145_local (args : Fin 3 → ℕ) :
    node145.evaluate (fun r => eval args (table r)) = eval args node145.meaning := by
  change eval (fun i => eval args (table (node145.sources i))) node145.formula = _
  have h : (fun i => eval args (table (node145.sources i))) =
      (fun i => eval args (sourceExprs145 i)) := by
    funext i
    rw [congrFun node145_sources i]
  rw [h]
  exact node145_value args

theorem node146_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs146 i)) node146.formula =
      eval args node146.meaning := by
  intro args
  rfl

theorem node146_sources :
    (fun i => table (node146.sources i)) = sourceExprs146 := by
  funext i
  fin_cases i <;> rfl

theorem node146_local (args : Fin 3 → ℕ) :
    node146.evaluate (fun r => eval args (table r)) = eval args node146.meaning := by
  change eval (fun i => eval args (table (node146.sources i))) node146.formula = _
  have h : (fun i => eval args (table (node146.sources i))) =
      (fun i => eval args (sourceExprs146 i)) := by
    funext i
    rw [congrFun node146_sources i]
  rw [h]
  exact node146_value args

theorem node147_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs147 i)) node147.formula =
      eval args node147.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning142 ≤ eval args meaning143 then 1 else 0 : ℕ) then eval args meaning138 else eval args meaning141) = (if eval args meaning142 ≤ eval args meaning143 then eval args meaning138 else eval args meaning141)
  exact select_flag_value _ _ _ _

theorem node147_sources :
    (fun i => table (node147.sources i)) = sourceExprs147 := by
  funext i
  fin_cases i <;> rfl

theorem node147_local (args : Fin 3 → ℕ) :
    node147.evaluate (fun r => eval args (table r)) = eval args node147.meaning := by
  change eval (fun i => eval args (table (node147.sources i))) node147.formula = _
  have h : (fun i => eval args (table (node147.sources i))) =
      (fun i => eval args (sourceExprs147 i)) := by
    funext i
    rw [congrFun node147_sources i]
  rw [h]
  exact node147_value args

theorem node148_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs148 i)) node148.formula =
      eval args node148.meaning := by
  intro args
  rfl

theorem node148_sources :
    (fun i => table (node148.sources i)) = sourceExprs148 := by
  funext i
  fin_cases i <;> rfl

theorem node148_local (args : Fin 3 → ℕ) :
    node148.evaluate (fun r => eval args (table r)) = eval args node148.meaning := by
  change eval (fun i => eval args (table (node148.sources i))) node148.formula = _
  have h : (fun i => eval args (table (node148.sources i))) =
      (fun i => eval args (sourceExprs148 i)) := by
    funext i
    rw [congrFun node148_sources i]
  rw [h]
  exact node148_value args

theorem node149_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs149 i)) node149.formula =
      eval args node149.meaning := by
  intro args
  rfl

theorem node149_sources :
    (fun i => table (node149.sources i)) = sourceExprs149 := by
  funext i
  fin_cases i <;> rfl

theorem node149_local (args : Fin 3 → ℕ) :
    node149.evaluate (fun r => eval args (table r)) = eval args node149.meaning := by
  change eval (fun i => eval args (table (node149.sources i))) node149.formula = _
  have h : (fun i => eval args (table (node149.sources i))) =
      (fun i => eval args (sourceExprs149 i)) := by
    funext i
    rw [congrFun node149_sources i]
  rw [h]
  exact node149_value args

theorem node150_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs150 i)) node150.formula =
      eval args node150.meaning := by
  intro args
  rfl

theorem node150_sources :
    (fun i => table (node150.sources i)) = sourceExprs150 := by
  funext i
  fin_cases i <;> rfl

theorem node150_local (args : Fin 3 → ℕ) :
    node150.evaluate (fun r => eval args (table r)) = eval args node150.meaning := by
  change eval (fun i => eval args (table (node150.sources i))) node150.formula = _
  have h : (fun i => eval args (table (node150.sources i))) =
      (fun i => eval args (sourceExprs150 i)) := by
    funext i
    rw [congrFun node150_sources i]
  rw [h]
  exact node150_value args

theorem node151_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs151 i)) node151.formula =
      eval args node151.meaning := by
  intro args
  rfl

theorem node151_sources :
    (fun i => table (node151.sources i)) = sourceExprs151 := by
  funext i
  fin_cases i <;> rfl

theorem node151_local (args : Fin 3 → ℕ) :
    node151.evaluate (fun r => eval args (table r)) = eval args node151.meaning := by
  change eval (fun i => eval args (table (node151.sources i))) node151.formula = _
  have h : (fun i => eval args (table (node151.sources i))) =
      (fun i => eval args (sourceExprs151 i)) := by
    funext i
    rw [congrFun node151_sources i]
  rw [h]
  exact node151_value args

theorem node152_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs152 i)) node152.formula =
      eval args node152.meaning := by
  intro args
  rfl

theorem node152_sources :
    (fun i => table (node152.sources i)) = sourceExprs152 := by
  funext i
  fin_cases i <;> rfl

theorem node152_local (args : Fin 3 → ℕ) :
    node152.evaluate (fun r => eval args (table r)) = eval args node152.meaning := by
  change eval (fun i => eval args (table (node152.sources i))) node152.formula = _
  have h : (fun i => eval args (table (node152.sources i))) =
      (fun i => eval args (sourceExprs152 i)) := by
    funext i
    rw [congrFun node152_sources i]
  rw [h]
  exact node152_value args

end SchurFormal.NativeSchedule.Circuit
