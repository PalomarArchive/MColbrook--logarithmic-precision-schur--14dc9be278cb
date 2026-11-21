module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node153_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs153 i)) node153.formula =
      eval args node153.meaning := by
  intro args
  rfl

theorem node153_sources :
    (fun i => table (node153.sources i)) = sourceExprs153 := by
  funext i
  fin_cases i <;> rfl

theorem node153_local (args : Fin 3 → ℕ) :
    node153.evaluate (fun r => eval args (table r)) = eval args node153.meaning := by
  change eval (fun i => eval args (table (node153.sources i))) node153.formula = _
  have h : (fun i => eval args (table (node153.sources i))) =
      (fun i => eval args (sourceExprs153 i)) := by
    funext i
    rw [congrFun node153_sources i]
  rw [h]
  exact node153_value args

theorem node154_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs154 i)) node154.formula =
      eval args node154.meaning := by
  intro args
  rfl

theorem node154_sources :
    (fun i => table (node154.sources i)) = sourceExprs154 := by
  funext i
  fin_cases i <;> rfl

theorem node154_local (args : Fin 3 → ℕ) :
    node154.evaluate (fun r => eval args (table r)) = eval args node154.meaning := by
  change eval (fun i => eval args (table (node154.sources i))) node154.formula = _
  have h : (fun i => eval args (table (node154.sources i))) =
      (fun i => eval args (sourceExprs154 i)) := by
    funext i
    rw [congrFun node154_sources i]
  rw [h]
  exact node154_value args

theorem node155_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs155 i)) node155.formula =
      eval args node155.meaning := by
  intro args
  rfl

theorem node155_sources :
    (fun i => table (node155.sources i)) = sourceExprs155 := by
  funext i
  fin_cases i <;> rfl

theorem node155_local (args : Fin 3 → ℕ) :
    node155.evaluate (fun r => eval args (table r)) = eval args node155.meaning := by
  change eval (fun i => eval args (table (node155.sources i))) node155.formula = _
  have h : (fun i => eval args (table (node155.sources i))) =
      (fun i => eval args (sourceExprs155 i)) := by
    funext i
    rw [congrFun node155_sources i]
  rw [h]
  exact node155_value args

theorem node156_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs156 i)) node156.formula =
      eval args node156.meaning := by
  intro args
  rfl

theorem node156_sources :
    (fun i => table (node156.sources i)) = sourceExprs156 := by
  funext i
  fin_cases i <;> rfl

theorem node156_local (args : Fin 3 → ℕ) :
    node156.evaluate (fun r => eval args (table r)) = eval args node156.meaning := by
  change eval (fun i => eval args (table (node156.sources i))) node156.formula = _
  have h : (fun i => eval args (table (node156.sources i))) =
      (fun i => eval args (sourceExprs156 i)) := by
    funext i
    rw [congrFun node156_sources i]
  rw [h]
  exact node156_value args

theorem node157_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs157 i)) node157.formula =
      eval args node157.meaning := by
  intro args
  rfl

theorem node157_sources :
    (fun i => table (node157.sources i)) = sourceExprs157 := by
  funext i
  fin_cases i <;> rfl

theorem node157_local (args : Fin 3 → ℕ) :
    node157.evaluate (fun r => eval args (table r)) = eval args node157.meaning := by
  change eval (fun i => eval args (table (node157.sources i))) node157.formula = _
  have h : (fun i => eval args (table (node157.sources i))) =
      (fun i => eval args (sourceExprs157 i)) := by
    funext i
    rw [congrFun node157_sources i]
  rw [h]
  exact node157_value args

theorem node158_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs158 i)) node158.formula =
      eval args node158.meaning := by
  intro args
  rfl

theorem node158_sources :
    (fun i => table (node158.sources i)) = sourceExprs158 := by
  funext i
  fin_cases i <;> rfl

theorem node158_local (args : Fin 3 → ℕ) :
    node158.evaluate (fun r => eval args (table r)) = eval args node158.meaning := by
  change eval (fun i => eval args (table (node158.sources i))) node158.formula = _
  have h : (fun i => eval args (table (node158.sources i))) =
      (fun i => eval args (sourceExprs158 i)) := by
    funext i
    rw [congrFun node158_sources i]
  rw [h]
  exact node158_value args

theorem node159_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs159 i)) node159.formula =
      eval args node159.meaning := by
  intro args
  rfl

theorem node159_sources :
    (fun i => table (node159.sources i)) = sourceExprs159 := by
  funext i
  fin_cases i <;> rfl

theorem node159_local (args : Fin 3 → ℕ) :
    node159.evaluate (fun r => eval args (table r)) = eval args node159.meaning := by
  change eval (fun i => eval args (table (node159.sources i))) node159.formula = _
  have h : (fun i => eval args (table (node159.sources i))) =
      (fun i => eval args (sourceExprs159 i)) := by
    funext i
    rw [congrFun node159_sources i]
  rw [h]
  exact node159_value args

theorem node160_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs160 i)) node160.formula =
      eval args node160.meaning := by
  intro args
  rfl

theorem node160_sources :
    (fun i => table (node160.sources i)) = sourceExprs160 := by
  funext i
  fin_cases i <;> rfl

theorem node160_local (args : Fin 3 → ℕ) :
    node160.evaluate (fun r => eval args (table r)) = eval args node160.meaning := by
  change eval (fun i => eval args (table (node160.sources i))) node160.formula = _
  have h : (fun i => eval args (table (node160.sources i))) =
      (fun i => eval args (sourceExprs160 i)) := by
    funext i
    rw [congrFun node160_sources i]
  rw [h]
  exact node160_value args

theorem node161_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs161 i)) node161.formula =
      eval args node161.meaning := by
  intro args
  rfl

theorem node161_sources :
    (fun i => table (node161.sources i)) = sourceExprs161 := by
  funext i
  fin_cases i <;> rfl

theorem node161_local (args : Fin 3 → ℕ) :
    node161.evaluate (fun r => eval args (table r)) = eval args node161.meaning := by
  change eval (fun i => eval args (table (node161.sources i))) node161.formula = _
  have h : (fun i => eval args (table (node161.sources i))) =
      (fun i => eval args (sourceExprs161 i)) := by
    funext i
    rw [congrFun node161_sources i]
  rw [h]
  exact node161_value args

theorem node162_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs162 i)) node162.formula =
      eval args node162.meaning := by
  intro args
  rfl

theorem node162_sources :
    (fun i => table (node162.sources i)) = sourceExprs162 := by
  funext i
  fin_cases i <;> rfl

theorem node162_local (args : Fin 3 → ℕ) :
    node162.evaluate (fun r => eval args (table r)) = eval args node162.meaning := by
  change eval (fun i => eval args (table (node162.sources i))) node162.formula = _
  have h : (fun i => eval args (table (node162.sources i))) =
      (fun i => eval args (sourceExprs162 i)) := by
    funext i
    rw [congrFun node162_sources i]
  rw [h]
  exact node162_value args

theorem node163_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs163 i)) node163.formula =
      eval args node163.meaning := by
  intro args
  rfl

theorem node163_sources :
    (fun i => table (node163.sources i)) = sourceExprs163 := by
  funext i
  fin_cases i <;> rfl

theorem node163_local (args : Fin 3 → ℕ) :
    node163.evaluate (fun r => eval args (table r)) = eval args node163.meaning := by
  change eval (fun i => eval args (table (node163.sources i))) node163.formula = _
  have h : (fun i => eval args (table (node163.sources i))) =
      (fun i => eval args (sourceExprs163 i)) := by
    funext i
    rw [congrFun node163_sources i]
  rw [h]
  exact node163_value args

theorem node164_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs164 i)) node164.formula =
      eval args node164.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning161 ≤ eval args meaning162 then 1 else 0 : ℕ) then eval args meaning153 else eval args meaning159) = (if eval args meaning161 ≤ eval args meaning162 then eval args meaning153 else eval args meaning159)
  exact select_flag_value _ _ _ _

theorem node164_sources :
    (fun i => table (node164.sources i)) = sourceExprs164 := by
  funext i
  fin_cases i <;> rfl

theorem node164_local (args : Fin 3 → ℕ) :
    node164.evaluate (fun r => eval args (table r)) = eval args node164.meaning := by
  change eval (fun i => eval args (table (node164.sources i))) node164.formula = _
  have h : (fun i => eval args (table (node164.sources i))) =
      (fun i => eval args (sourceExprs164 i)) := by
    funext i
    rw [congrFun node164_sources i]
  rw [h]
  exact node164_value args

theorem node165_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs165 i)) node165.formula =
      eval args node165.meaning := by
  intro args
  rfl

theorem node165_sources :
    (fun i => table (node165.sources i)) = sourceExprs165 := by
  funext i
  fin_cases i <;> rfl

theorem node165_local (args : Fin 3 → ℕ) :
    node165.evaluate (fun r => eval args (table r)) = eval args node165.meaning := by
  change eval (fun i => eval args (table (node165.sources i))) node165.formula = _
  have h : (fun i => eval args (table (node165.sources i))) =
      (fun i => eval args (sourceExprs165 i)) := by
    funext i
    rw [congrFun node165_sources i]
  rw [h]
  exact node165_value args

theorem node166_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs166 i)) node166.formula =
      eval args node166.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning161 ≤ eval args meaning162 then 1 else 0 : ℕ) then eval args meaning154 else eval args meaning160) = (if eval args meaning161 ≤ eval args meaning162 then eval args meaning154 else eval args meaning160)
  exact select_flag_value _ _ _ _

theorem node166_sources :
    (fun i => table (node166.sources i)) = sourceExprs166 := by
  funext i
  fin_cases i <;> rfl

theorem node166_local (args : Fin 3 → ℕ) :
    node166.evaluate (fun r => eval args (table r)) = eval args node166.meaning := by
  change eval (fun i => eval args (table (node166.sources i))) node166.formula = _
  have h : (fun i => eval args (table (node166.sources i))) =
      (fun i => eval args (sourceExprs166 i)) := by
    funext i
    rw [congrFun node166_sources i]
  rw [h]
  exact node166_value args

theorem node167_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs167 i)) node167.formula =
      eval args node167.meaning := by
  intro args
  rfl

theorem node167_sources :
    (fun i => table (node167.sources i)) = sourceExprs167 := by
  funext i
  fin_cases i <;> rfl

theorem node167_local (args : Fin 3 → ℕ) :
    node167.evaluate (fun r => eval args (table r)) = eval args node167.meaning := by
  change eval (fun i => eval args (table (node167.sources i))) node167.formula = _
  have h : (fun i => eval args (table (node167.sources i))) =
      (fun i => eval args (sourceExprs167 i)) := by
    funext i
    rw [congrFun node167_sources i]
  rw [h]
  exact node167_value args

theorem node168_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs168 i)) node168.formula =
      eval args node168.meaning := by
  intro args
  rfl

theorem node168_sources :
    (fun i => table (node168.sources i)) = sourceExprs168 := by
  funext i
  fin_cases i <;> rfl

theorem node168_local (args : Fin 3 → ℕ) :
    node168.evaluate (fun r => eval args (table r)) = eval args node168.meaning := by
  change eval (fun i => eval args (table (node168.sources i))) node168.formula = _
  have h : (fun i => eval args (table (node168.sources i))) =
      (fun i => eval args (sourceExprs168 i)) := by
    funext i
    rw [congrFun node168_sources i]
  rw [h]
  exact node168_value args

theorem node169_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs169 i)) node169.formula =
      eval args node169.meaning := by
  intro args
  rfl

theorem node169_sources :
    (fun i => table (node169.sources i)) = sourceExprs169 := by
  funext i
  fin_cases i <;> rfl

theorem node169_local (args : Fin 3 → ℕ) :
    node169.evaluate (fun r => eval args (table r)) = eval args node169.meaning := by
  change eval (fun i => eval args (table (node169.sources i))) node169.formula = _
  have h : (fun i => eval args (table (node169.sources i))) =
      (fun i => eval args (sourceExprs169 i)) := by
    funext i
    rw [congrFun node169_sources i]
  rw [h]
  exact node169_value args

theorem node170_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs170 i)) node170.formula =
      eval args node170.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning167 ≤ eval args meaning168 then 1 else 0 : ℕ) then eval args meaning7 else eval args meaning164) = (if eval args meaning167 ≤ eval args meaning168 then eval args meaning7 else eval args meaning164)
  exact select_flag_value _ _ _ _

theorem node170_sources :
    (fun i => table (node170.sources i)) = sourceExprs170 := by
  funext i
  fin_cases i <;> rfl

theorem node170_local (args : Fin 3 → ℕ) :
    node170.evaluate (fun r => eval args (table r)) = eval args node170.meaning := by
  change eval (fun i => eval args (table (node170.sources i))) node170.formula = _
  have h : (fun i => eval args (table (node170.sources i))) =
      (fun i => eval args (sourceExprs170 i)) := by
    funext i
    rw [congrFun node170_sources i]
  rw [h]
  exact node170_value args

theorem node171_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs171 i)) node171.formula =
      eval args node171.meaning := by
  intro args
  rfl

theorem node171_sources :
    (fun i => table (node171.sources i)) = sourceExprs171 := by
  funext i
  fin_cases i <;> rfl

theorem node171_local (args : Fin 3 → ℕ) :
    node171.evaluate (fun r => eval args (table r)) = eval args node171.meaning := by
  change eval (fun i => eval args (table (node171.sources i))) node171.formula = _
  have h : (fun i => eval args (table (node171.sources i))) =
      (fun i => eval args (sourceExprs171 i)) := by
    funext i
    rw [congrFun node171_sources i]
  rw [h]
  exact node171_value args

theorem node172_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs172 i)) node172.formula =
      eval args node172.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning167 ≤ eval args meaning168 then 1 else 0 : ℕ) then eval args meaning148 else eval args meaning166) = (if eval args meaning167 ≤ eval args meaning168 then eval args meaning148 else eval args meaning166)
  exact select_flag_value _ _ _ _

theorem node172_sources :
    (fun i => table (node172.sources i)) = sourceExprs172 := by
  funext i
  fin_cases i <;> rfl

theorem node172_local (args : Fin 3 → ℕ) :
    node172.evaluate (fun r => eval args (table r)) = eval args node172.meaning := by
  change eval (fun i => eval args (table (node172.sources i))) node172.formula = _
  have h : (fun i => eval args (table (node172.sources i))) =
      (fun i => eval args (sourceExprs172 i)) := by
    funext i
    rw [congrFun node172_sources i]
  rw [h]
  exact node172_value args

theorem node173_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs173 i)) node173.formula =
      eval args node173.meaning := by
  intro args
  rfl

theorem node173_sources :
    (fun i => table (node173.sources i)) = sourceExprs173 := by
  funext i
  fin_cases i <;> rfl

theorem node173_local (args : Fin 3 → ℕ) :
    node173.evaluate (fun r => eval args (table r)) = eval args node173.meaning := by
  change eval (fun i => eval args (table (node173.sources i))) node173.formula = _
  have h : (fun i => eval args (table (node173.sources i))) =
      (fun i => eval args (sourceExprs173 i)) := by
    funext i
    rw [congrFun node173_sources i]
  rw [h]
  exact node173_value args

theorem node174_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs174 i)) node174.formula =
      eval args node174.meaning := by
  intro args
  rfl

theorem node174_sources :
    (fun i => table (node174.sources i)) = sourceExprs174 := by
  funext i
  fin_cases i <;> rfl

theorem node174_local (args : Fin 3 → ℕ) :
    node174.evaluate (fun r => eval args (table r)) = eval args node174.meaning := by
  change eval (fun i => eval args (table (node174.sources i))) node174.formula = _
  have h : (fun i => eval args (table (node174.sources i))) =
      (fun i => eval args (sourceExprs174 i)) := by
    funext i
    rw [congrFun node174_sources i]
  rw [h]
  exact node174_value args

theorem node175_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs175 i)) node175.formula =
      eval args node175.meaning := by
  intro args
  rfl

theorem node175_sources :
    (fun i => table (node175.sources i)) = sourceExprs175 := by
  funext i
  fin_cases i <;> rfl

theorem node175_local (args : Fin 3 → ℕ) :
    node175.evaluate (fun r => eval args (table r)) = eval args node175.meaning := by
  change eval (fun i => eval args (table (node175.sources i))) node175.formula = _
  have h : (fun i => eval args (table (node175.sources i))) =
      (fun i => eval args (sourceExprs175 i)) := by
    funext i
    rw [congrFun node175_sources i]
  rw [h]
  exact node175_value args

theorem node176_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs176 i)) node176.formula =
      eval args node176.meaning := by
  intro args
  rfl

theorem node176_sources :
    (fun i => table (node176.sources i)) = sourceExprs176 := by
  funext i
  fin_cases i <;> rfl

theorem node176_local (args : Fin 3 → ℕ) :
    node176.evaluate (fun r => eval args (table r)) = eval args node176.meaning := by
  change eval (fun i => eval args (table (node176.sources i))) node176.formula = _
  have h : (fun i => eval args (table (node176.sources i))) =
      (fun i => eval args (sourceExprs176 i)) := by
    funext i
    rw [congrFun node176_sources i]
  rw [h]
  exact node176_value args

theorem node177_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs177 i)) node177.formula =
      eval args node177.meaning := by
  intro args
  rfl

theorem node177_sources :
    (fun i => table (node177.sources i)) = sourceExprs177 := by
  funext i
  fin_cases i <;> rfl

theorem node177_local (args : Fin 3 → ℕ) :
    node177.evaluate (fun r => eval args (table r)) = eval args node177.meaning := by
  change eval (fun i => eval args (table (node177.sources i))) node177.formula = _
  have h : (fun i => eval args (table (node177.sources i))) =
      (fun i => eval args (sourceExprs177 i)) := by
    funext i
    rw [congrFun node177_sources i]
  rw [h]
  exact node177_value args

theorem node178_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs178 i)) node178.formula =
      eval args node178.meaning := by
  intro args
  rfl

theorem node178_sources :
    (fun i => table (node178.sources i)) = sourceExprs178 := by
  funext i
  fin_cases i <;> rfl

theorem node178_local (args : Fin 3 → ℕ) :
    node178.evaluate (fun r => eval args (table r)) = eval args node178.meaning := by
  change eval (fun i => eval args (table (node178.sources i))) node178.formula = _
  have h : (fun i => eval args (table (node178.sources i))) =
      (fun i => eval args (sourceExprs178 i)) := by
    funext i
    rw [congrFun node178_sources i]
  rw [h]
  exact node178_value args

theorem node179_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs179 i)) node179.formula =
      eval args node179.meaning := by
  intro args
  rfl

theorem node179_sources :
    (fun i => table (node179.sources i)) = sourceExprs179 := by
  funext i
  fin_cases i <;> rfl

theorem node179_local (args : Fin 3 → ℕ) :
    node179.evaluate (fun r => eval args (table r)) = eval args node179.meaning := by
  change eval (fun i => eval args (table (node179.sources i))) node179.formula = _
  have h : (fun i => eval args (table (node179.sources i))) =
      (fun i => eval args (sourceExprs179 i)) := by
    funext i
    rw [congrFun node179_sources i]
  rw [h]
  exact node179_value args

theorem node180_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs180 i)) node180.formula =
      eval args node180.meaning := by
  intro args
  rfl

theorem node180_sources :
    (fun i => table (node180.sources i)) = sourceExprs180 := by
  funext i
  fin_cases i <;> rfl

theorem node180_local (args : Fin 3 → ℕ) :
    node180.evaluate (fun r => eval args (table r)) = eval args node180.meaning := by
  change eval (fun i => eval args (table (node180.sources i))) node180.formula = _
  have h : (fun i => eval args (table (node180.sources i))) =
      (fun i => eval args (sourceExprs180 i)) := by
    funext i
    rw [congrFun node180_sources i]
  rw [h]
  exact node180_value args

theorem node181_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs181 i)) node181.formula =
      eval args node181.meaning := by
  intro args
  rfl

theorem node181_sources :
    (fun i => table (node181.sources i)) = sourceExprs181 := by
  funext i
  fin_cases i <;> rfl

theorem node181_local (args : Fin 3 → ℕ) :
    node181.evaluate (fun r => eval args (table r)) = eval args node181.meaning := by
  change eval (fun i => eval args (table (node181.sources i))) node181.formula = _
  have h : (fun i => eval args (table (node181.sources i))) =
      (fun i => eval args (sourceExprs181 i)) := by
    funext i
    rw [congrFun node181_sources i]
  rw [h]
  exact node181_value args

theorem node182_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs182 i)) node182.formula =
      eval args node182.meaning := by
  intro args
  rfl

theorem node182_sources :
    (fun i => table (node182.sources i)) = sourceExprs182 := by
  funext i
  fin_cases i <;> rfl

theorem node182_local (args : Fin 3 → ℕ) :
    node182.evaluate (fun r => eval args (table r)) = eval args node182.meaning := by
  change eval (fun i => eval args (table (node182.sources i))) node182.formula = _
  have h : (fun i => eval args (table (node182.sources i))) =
      (fun i => eval args (sourceExprs182 i)) := by
    funext i
    rw [congrFun node182_sources i]
  rw [h]
  exact node182_value args

end SchurFormal.NativeSchedule.Circuit
