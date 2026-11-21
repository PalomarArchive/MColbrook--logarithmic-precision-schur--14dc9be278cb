module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node183_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs183 i)) node183.formula =
      eval args node183.meaning := by
  intro args
  rfl

theorem node183_sources :
    (fun i => table (node183.sources i)) = sourceExprs183 := by
  funext i
  fin_cases i <;> rfl

theorem node183_local (args : Fin 3 → ℕ) :
    node183.evaluate (fun r => eval args (table r)) = eval args node183.meaning := by
  change eval (fun i => eval args (table (node183.sources i))) node183.formula = _
  have h : (fun i => eval args (table (node183.sources i))) =
      (fun i => eval args (sourceExprs183 i)) := by
    funext i
    rw [congrFun node183_sources i]
  rw [h]
  exact node183_value args

theorem node184_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs184 i)) node184.formula =
      eval args node184.meaning := by
  intro args
  rfl

theorem node184_sources :
    (fun i => table (node184.sources i)) = sourceExprs184 := by
  funext i
  fin_cases i <;> rfl

theorem node184_local (args : Fin 3 → ℕ) :
    node184.evaluate (fun r => eval args (table r)) = eval args node184.meaning := by
  change eval (fun i => eval args (table (node184.sources i))) node184.formula = _
  have h : (fun i => eval args (table (node184.sources i))) =
      (fun i => eval args (sourceExprs184 i)) := by
    funext i
    rw [congrFun node184_sources i]
  rw [h]
  exact node184_value args

theorem node185_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs185 i)) node185.formula =
      eval args node185.meaning := by
  intro args
  rfl

theorem node185_sources :
    (fun i => table (node185.sources i)) = sourceExprs185 := by
  funext i
  fin_cases i <;> rfl

theorem node185_local (args : Fin 3 → ℕ) :
    node185.evaluate (fun r => eval args (table r)) = eval args node185.meaning := by
  change eval (fun i => eval args (table (node185.sources i))) node185.formula = _
  have h : (fun i => eval args (table (node185.sources i))) =
      (fun i => eval args (sourceExprs185 i)) := by
    funext i
    rw [congrFun node185_sources i]
  rw [h]
  exact node185_value args

theorem node186_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs186 i)) node186.formula =
      eval args node186.meaning := by
  intro args
  rfl

theorem node186_sources :
    (fun i => table (node186.sources i)) = sourceExprs186 := by
  funext i
  fin_cases i <;> rfl

theorem node186_local (args : Fin 3 → ℕ) :
    node186.evaluate (fun r => eval args (table r)) = eval args node186.meaning := by
  change eval (fun i => eval args (table (node186.sources i))) node186.formula = _
  have h : (fun i => eval args (table (node186.sources i))) =
      (fun i => eval args (sourceExprs186 i)) := by
    funext i
    rw [congrFun node186_sources i]
  rw [h]
  exact node186_value args

theorem node187_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs187 i)) node187.formula =
      eval args node187.meaning := by
  intro args
  rfl

theorem node187_sources :
    (fun i => table (node187.sources i)) = sourceExprs187 := by
  funext i
  fin_cases i <;> rfl

theorem node187_local (args : Fin 3 → ℕ) :
    node187.evaluate (fun r => eval args (table r)) = eval args node187.meaning := by
  change eval (fun i => eval args (table (node187.sources i))) node187.formula = _
  have h : (fun i => eval args (table (node187.sources i))) =
      (fun i => eval args (sourceExprs187 i)) := by
    funext i
    rw [congrFun node187_sources i]
  rw [h]
  exact node187_value args

theorem node188_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs188 i)) node188.formula =
      eval args node188.meaning := by
  intro args
  rfl

theorem node188_sources :
    (fun i => table (node188.sources i)) = sourceExprs188 := by
  funext i
  fin_cases i <;> rfl

theorem node188_local (args : Fin 3 → ℕ) :
    node188.evaluate (fun r => eval args (table r)) = eval args node188.meaning := by
  change eval (fun i => eval args (table (node188.sources i))) node188.formula = _
  have h : (fun i => eval args (table (node188.sources i))) =
      (fun i => eval args (sourceExprs188 i)) := by
    funext i
    rw [congrFun node188_sources i]
  rw [h]
  exact node188_value args

theorem node189_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs189 i)) node189.formula =
      eval args node189.meaning := by
  intro args
  rfl

theorem node189_sources :
    (fun i => table (node189.sources i)) = sourceExprs189 := by
  funext i
  fin_cases i <;> rfl

theorem node189_local (args : Fin 3 → ℕ) :
    node189.evaluate (fun r => eval args (table r)) = eval args node189.meaning := by
  change eval (fun i => eval args (table (node189.sources i))) node189.formula = _
  have h : (fun i => eval args (table (node189.sources i))) =
      (fun i => eval args (sourceExprs189 i)) := by
    funext i
    rw [congrFun node189_sources i]
  rw [h]
  exact node189_value args

theorem node190_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs190 i)) node190.formula =
      eval args node190.meaning := by
  intro args
  rfl

theorem node190_sources :
    (fun i => table (node190.sources i)) = sourceExprs190 := by
  funext i
  fin_cases i <;> rfl

theorem node190_local (args : Fin 3 → ℕ) :
    node190.evaluate (fun r => eval args (table r)) = eval args node190.meaning := by
  change eval (fun i => eval args (table (node190.sources i))) node190.formula = _
  have h : (fun i => eval args (table (node190.sources i))) =
      (fun i => eval args (sourceExprs190 i)) := by
    funext i
    rw [congrFun node190_sources i]
  rw [h]
  exact node190_value args

theorem node191_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs191 i)) node191.formula =
      eval args node191.meaning := by
  intro args
  rfl

theorem node191_sources :
    (fun i => table (node191.sources i)) = sourceExprs191 := by
  funext i
  fin_cases i <;> rfl

theorem node191_local (args : Fin 3 → ℕ) :
    node191.evaluate (fun r => eval args (table r)) = eval args node191.meaning := by
  change eval (fun i => eval args (table (node191.sources i))) node191.formula = _
  have h : (fun i => eval args (table (node191.sources i))) =
      (fun i => eval args (sourceExprs191 i)) := by
    funext i
    rw [congrFun node191_sources i]
  rw [h]
  exact node191_value args

theorem node192_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs192 i)) node192.formula =
      eval args node192.meaning := by
  intro args
  rfl

theorem node192_sources :
    (fun i => table (node192.sources i)) = sourceExprs192 := by
  funext i
  fin_cases i <;> rfl

theorem node192_local (args : Fin 3 → ℕ) :
    node192.evaluate (fun r => eval args (table r)) = eval args node192.meaning := by
  change eval (fun i => eval args (table (node192.sources i))) node192.formula = _
  have h : (fun i => eval args (table (node192.sources i))) =
      (fun i => eval args (sourceExprs192 i)) := by
    funext i
    rw [congrFun node192_sources i]
  rw [h]
  exact node192_value args

theorem node193_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs193 i)) node193.formula =
      eval args node193.meaning := by
  intro args
  rfl

theorem node193_sources :
    (fun i => table (node193.sources i)) = sourceExprs193 := by
  funext i
  fin_cases i <;> rfl

theorem node193_local (args : Fin 3 → ℕ) :
    node193.evaluate (fun r => eval args (table r)) = eval args node193.meaning := by
  change eval (fun i => eval args (table (node193.sources i))) node193.formula = _
  have h : (fun i => eval args (table (node193.sources i))) =
      (fun i => eval args (sourceExprs193 i)) := by
    funext i
    rw [congrFun node193_sources i]
  rw [h]
  exact node193_value args

theorem node194_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs194 i)) node194.formula =
      eval args node194.meaning := by
  intro args
  rfl

theorem node194_sources :
    (fun i => table (node194.sources i)) = sourceExprs194 := by
  funext i
  fin_cases i <;> rfl

theorem node194_local (args : Fin 3 → ℕ) :
    node194.evaluate (fun r => eval args (table r)) = eval args node194.meaning := by
  change eval (fun i => eval args (table (node194.sources i))) node194.formula = _
  have h : (fun i => eval args (table (node194.sources i))) =
      (fun i => eval args (sourceExprs194 i)) := by
    funext i
    rw [congrFun node194_sources i]
  rw [h]
  exact node194_value args

theorem node195_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs195 i)) node195.formula =
      eval args node195.meaning := by
  intro args
  rfl

theorem node195_sources :
    (fun i => table (node195.sources i)) = sourceExprs195 := by
  funext i
  fin_cases i <;> rfl

theorem node195_local (args : Fin 3 → ℕ) :
    node195.evaluate (fun r => eval args (table r)) = eval args node195.meaning := by
  change eval (fun i => eval args (table (node195.sources i))) node195.formula = _
  have h : (fun i => eval args (table (node195.sources i))) =
      (fun i => eval args (sourceExprs195 i)) := by
    funext i
    rw [congrFun node195_sources i]
  rw [h]
  exact node195_value args

theorem node196_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs196 i)) node196.formula =
      eval args node196.meaning := by
  intro args
  rfl

theorem node196_sources :
    (fun i => table (node196.sources i)) = sourceExprs196 := by
  funext i
  fin_cases i <;> rfl

theorem node196_local (args : Fin 3 → ℕ) :
    node196.evaluate (fun r => eval args (table r)) = eval args node196.meaning := by
  change eval (fun i => eval args (table (node196.sources i))) node196.formula = _
  have h : (fun i => eval args (table (node196.sources i))) =
      (fun i => eval args (sourceExprs196 i)) := by
    funext i
    rw [congrFun node196_sources i]
  rw [h]
  exact node196_value args

theorem node197_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs197 i)) node197.formula =
      eval args node197.meaning := by
  intro args
  rfl

theorem node197_sources :
    (fun i => table (node197.sources i)) = sourceExprs197 := by
  funext i
  fin_cases i <;> rfl

theorem node197_local (args : Fin 3 → ℕ) :
    node197.evaluate (fun r => eval args (table r)) = eval args node197.meaning := by
  change eval (fun i => eval args (table (node197.sources i))) node197.formula = _
  have h : (fun i => eval args (table (node197.sources i))) =
      (fun i => eval args (sourceExprs197 i)) := by
    funext i
    rw [congrFun node197_sources i]
  rw [h]
  exact node197_value args

theorem node198_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs198 i)) node198.formula =
      eval args node198.meaning := by
  intro args
  rfl

theorem node198_sources :
    (fun i => table (node198.sources i)) = sourceExprs198 := by
  funext i
  fin_cases i <;> rfl

theorem node198_local (args : Fin 3 → ℕ) :
    node198.evaluate (fun r => eval args (table r)) = eval args node198.meaning := by
  change eval (fun i => eval args (table (node198.sources i))) node198.formula = _
  have h : (fun i => eval args (table (node198.sources i))) =
      (fun i => eval args (sourceExprs198 i)) := by
    funext i
    rw [congrFun node198_sources i]
  rw [h]
  exact node198_value args

theorem node199_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs199 i)) node199.formula =
      eval args node199.meaning := by
  intro args
  rfl

theorem node199_sources :
    (fun i => table (node199.sources i)) = sourceExprs199 := by
  funext i
  fin_cases i <;> rfl

theorem node199_local (args : Fin 3 → ℕ) :
    node199.evaluate (fun r => eval args (table r)) = eval args node199.meaning := by
  change eval (fun i => eval args (table (node199.sources i))) node199.formula = _
  have h : (fun i => eval args (table (node199.sources i))) =
      (fun i => eval args (sourceExprs199 i)) := by
    funext i
    rw [congrFun node199_sources i]
  rw [h]
  exact node199_value args

theorem node200_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs200 i)) node200.formula =
      eval args node200.meaning := by
  intro args
  rfl

theorem node200_sources :
    (fun i => table (node200.sources i)) = sourceExprs200 := by
  funext i
  fin_cases i <;> rfl

theorem node200_local (args : Fin 3 → ℕ) :
    node200.evaluate (fun r => eval args (table r)) = eval args node200.meaning := by
  change eval (fun i => eval args (table (node200.sources i))) node200.formula = _
  have h : (fun i => eval args (table (node200.sources i))) =
      (fun i => eval args (sourceExprs200 i)) := by
    funext i
    rw [congrFun node200_sources i]
  rw [h]
  exact node200_value args

theorem node201_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs201 i)) node201.formula =
      eval args node201.meaning := by
  intro args
  rfl

theorem node201_sources :
    (fun i => table (node201.sources i)) = sourceExprs201 := by
  funext i
  fin_cases i <;> rfl

theorem node201_local (args : Fin 3 → ℕ) :
    node201.evaluate (fun r => eval args (table r)) = eval args node201.meaning := by
  change eval (fun i => eval args (table (node201.sources i))) node201.formula = _
  have h : (fun i => eval args (table (node201.sources i))) =
      (fun i => eval args (sourceExprs201 i)) := by
    funext i
    rw [congrFun node201_sources i]
  rw [h]
  exact node201_value args

theorem node202_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs202 i)) node202.formula =
      eval args node202.meaning := by
  intro args
  rfl

theorem node202_sources :
    (fun i => table (node202.sources i)) = sourceExprs202 := by
  funext i
  fin_cases i <;> rfl

theorem node202_local (args : Fin 3 → ℕ) :
    node202.evaluate (fun r => eval args (table r)) = eval args node202.meaning := by
  change eval (fun i => eval args (table (node202.sources i))) node202.formula = _
  have h : (fun i => eval args (table (node202.sources i))) =
      (fun i => eval args (sourceExprs202 i)) := by
    funext i
    rw [congrFun node202_sources i]
  rw [h]
  exact node202_value args

theorem node203_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs203 i)) node203.formula =
      eval args node203.meaning := by
  intro args
  rfl

theorem node203_sources :
    (fun i => table (node203.sources i)) = sourceExprs203 := by
  funext i
  fin_cases i <;> rfl

theorem node203_local (args : Fin 3 → ℕ) :
    node203.evaluate (fun r => eval args (table r)) = eval args node203.meaning := by
  change eval (fun i => eval args (table (node203.sources i))) node203.formula = _
  have h : (fun i => eval args (table (node203.sources i))) =
      (fun i => eval args (sourceExprs203 i)) := by
    funext i
    rw [congrFun node203_sources i]
  rw [h]
  exact node203_value args

theorem node204_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs204 i)) node204.formula =
      eval args node204.meaning := by
  intro args
  rfl

theorem node204_sources :
    (fun i => table (node204.sources i)) = sourceExprs204 := by
  funext i
  fin_cases i <;> rfl

theorem node204_local (args : Fin 3 → ℕ) :
    node204.evaluate (fun r => eval args (table r)) = eval args node204.meaning := by
  change eval (fun i => eval args (table (node204.sources i))) node204.formula = _
  have h : (fun i => eval args (table (node204.sources i))) =
      (fun i => eval args (sourceExprs204 i)) := by
    funext i
    rw [congrFun node204_sources i]
  rw [h]
  exact node204_value args

theorem node205_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs205 i)) node205.formula =
      eval args node205.meaning := by
  intro args
  rfl

theorem node205_sources :
    (fun i => table (node205.sources i)) = sourceExprs205 := by
  funext i
  fin_cases i <;> rfl

theorem node205_local (args : Fin 3 → ℕ) :
    node205.evaluate (fun r => eval args (table r)) = eval args node205.meaning := by
  change eval (fun i => eval args (table (node205.sources i))) node205.formula = _
  have h : (fun i => eval args (table (node205.sources i))) =
      (fun i => eval args (sourceExprs205 i)) := by
    funext i
    rw [congrFun node205_sources i]
  rw [h]
  exact node205_value args

theorem node206_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs206 i)) node206.formula =
      eval args node206.meaning := by
  intro args
  rfl

theorem node206_sources :
    (fun i => table (node206.sources i)) = sourceExprs206 := by
  funext i
  fin_cases i <;> rfl

theorem node206_local (args : Fin 3 → ℕ) :
    node206.evaluate (fun r => eval args (table r)) = eval args node206.meaning := by
  change eval (fun i => eval args (table (node206.sources i))) node206.formula = _
  have h : (fun i => eval args (table (node206.sources i))) =
      (fun i => eval args (sourceExprs206 i)) := by
    funext i
    rw [congrFun node206_sources i]
  rw [h]
  exact node206_value args

theorem node207_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs207 i)) node207.formula =
      eval args node207.meaning := by
  intro args
  rfl

theorem node207_sources :
    (fun i => table (node207.sources i)) = sourceExprs207 := by
  funext i
  fin_cases i <;> rfl

theorem node207_local (args : Fin 3 → ℕ) :
    node207.evaluate (fun r => eval args (table r)) = eval args node207.meaning := by
  change eval (fun i => eval args (table (node207.sources i))) node207.formula = _
  have h : (fun i => eval args (table (node207.sources i))) =
      (fun i => eval args (sourceExprs207 i)) := by
    funext i
    rw [congrFun node207_sources i]
  rw [h]
  exact node207_value args

theorem node208_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs208 i)) node208.formula =
      eval args node208.meaning := by
  intro args
  rfl

theorem node208_sources :
    (fun i => table (node208.sources i)) = sourceExprs208 := by
  funext i
  fin_cases i <;> rfl

theorem node208_local (args : Fin 3 → ℕ) :
    node208.evaluate (fun r => eval args (table r)) = eval args node208.meaning := by
  change eval (fun i => eval args (table (node208.sources i))) node208.formula = _
  have h : (fun i => eval args (table (node208.sources i))) =
      (fun i => eval args (sourceExprs208 i)) := by
    funext i
    rw [congrFun node208_sources i]
  rw [h]
  exact node208_value args

theorem node209_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs209 i)) node209.formula =
      eval args node209.meaning := by
  intro args
  rfl

theorem node209_sources :
    (fun i => table (node209.sources i)) = sourceExprs209 := by
  funext i
  fin_cases i <;> rfl

theorem node209_local (args : Fin 3 → ℕ) :
    node209.evaluate (fun r => eval args (table r)) = eval args node209.meaning := by
  change eval (fun i => eval args (table (node209.sources i))) node209.formula = _
  have h : (fun i => eval args (table (node209.sources i))) =
      (fun i => eval args (sourceExprs209 i)) := by
    funext i
    rw [congrFun node209_sources i]
  rw [h]
  exact node209_value args

theorem node210_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs210 i)) node210.formula =
      eval args node210.meaning := by
  intro args
  rfl

theorem node210_sources :
    (fun i => table (node210.sources i)) = sourceExprs210 := by
  funext i
  fin_cases i <;> rfl

theorem node210_local (args : Fin 3 → ℕ) :
    node210.evaluate (fun r => eval args (table r)) = eval args node210.meaning := by
  change eval (fun i => eval args (table (node210.sources i))) node210.formula = _
  have h : (fun i => eval args (table (node210.sources i))) =
      (fun i => eval args (sourceExprs210 i)) := by
    funext i
    rw [congrFun node210_sources i]
  rw [h]
  exact node210_value args

theorem node211_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs211 i)) node211.formula =
      eval args node211.meaning := by
  intro args
  rfl

theorem node211_sources :
    (fun i => table (node211.sources i)) = sourceExprs211 := by
  funext i
  fin_cases i <;> rfl

theorem node211_local (args : Fin 3 → ℕ) :
    node211.evaluate (fun r => eval args (table r)) = eval args node211.meaning := by
  change eval (fun i => eval args (table (node211.sources i))) node211.formula = _
  have h : (fun i => eval args (table (node211.sources i))) =
      (fun i => eval args (sourceExprs211 i)) := by
    funext i
    rw [congrFun node211_sources i]
  rw [h]
  exact node211_value args

theorem node212_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs212 i)) node212.formula =
      eval args node212.meaning := by
  intro args
  rfl

theorem node212_sources :
    (fun i => table (node212.sources i)) = sourceExprs212 := by
  funext i
  fin_cases i <;> rfl

theorem node212_local (args : Fin 3 → ℕ) :
    node212.evaluate (fun r => eval args (table r)) = eval args node212.meaning := by
  change eval (fun i => eval args (table (node212.sources i))) node212.formula = _
  have h : (fun i => eval args (table (node212.sources i))) =
      (fun i => eval args (sourceExprs212 i)) := by
    funext i
    rw [congrFun node212_sources i]
  rw [h]
  exact node212_value args

end SchurFormal.NativeSchedule.Circuit
