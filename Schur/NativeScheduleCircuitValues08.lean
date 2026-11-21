module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node243_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs243 i)) node243.formula =
      eval args node243.meaning := by
  intro args
  rfl

theorem node243_sources :
    (fun i => table (node243.sources i)) = sourceExprs243 := by
  funext i
  fin_cases i <;> rfl

theorem node243_local (args : Fin 3 → ℕ) :
    node243.evaluate (fun r => eval args (table r)) = eval args node243.meaning := by
  change eval (fun i => eval args (table (node243.sources i))) node243.formula = _
  have h : (fun i => eval args (table (node243.sources i))) =
      (fun i => eval args (sourceExprs243 i)) := by
    funext i
    rw [congrFun node243_sources i]
  rw [h]
  exact node243_value args

theorem node244_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs244 i)) node244.formula =
      eval args node244.meaning := by
  intro args
  rfl

theorem node244_sources :
    (fun i => table (node244.sources i)) = sourceExprs244 := by
  funext i
  fin_cases i <;> rfl

theorem node244_local (args : Fin 3 → ℕ) :
    node244.evaluate (fun r => eval args (table r)) = eval args node244.meaning := by
  change eval (fun i => eval args (table (node244.sources i))) node244.formula = _
  have h : (fun i => eval args (table (node244.sources i))) =
      (fun i => eval args (sourceExprs244 i)) := by
    funext i
    rw [congrFun node244_sources i]
  rw [h]
  exact node244_value args

theorem node245_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs245 i)) node245.formula =
      eval args node245.meaning := by
  intro args
  rfl

theorem node245_sources :
    (fun i => table (node245.sources i)) = sourceExprs245 := by
  funext i
  fin_cases i <;> rfl

theorem node245_local (args : Fin 3 → ℕ) :
    node245.evaluate (fun r => eval args (table r)) = eval args node245.meaning := by
  change eval (fun i => eval args (table (node245.sources i))) node245.formula = _
  have h : (fun i => eval args (table (node245.sources i))) =
      (fun i => eval args (sourceExprs245 i)) := by
    funext i
    rw [congrFun node245_sources i]
  rw [h]
  exact node245_value args

theorem node246_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs246 i)) node246.formula =
      eval args node246.meaning := by
  intro args
  rfl

theorem node246_sources :
    (fun i => table (node246.sources i)) = sourceExprs246 := by
  funext i
  fin_cases i <;> rfl

theorem node246_local (args : Fin 3 → ℕ) :
    node246.evaluate (fun r => eval args (table r)) = eval args node246.meaning := by
  change eval (fun i => eval args (table (node246.sources i))) node246.formula = _
  have h : (fun i => eval args (table (node246.sources i))) =
      (fun i => eval args (sourceExprs246 i)) := by
    funext i
    rw [congrFun node246_sources i]
  rw [h]
  exact node246_value args

theorem node247_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs247 i)) node247.formula =
      eval args node247.meaning := by
  intro args
  rfl

theorem node247_sources :
    (fun i => table (node247.sources i)) = sourceExprs247 := by
  funext i
  fin_cases i <;> rfl

theorem node247_local (args : Fin 3 → ℕ) :
    node247.evaluate (fun r => eval args (table r)) = eval args node247.meaning := by
  change eval (fun i => eval args (table (node247.sources i))) node247.formula = _
  have h : (fun i => eval args (table (node247.sources i))) =
      (fun i => eval args (sourceExprs247 i)) := by
    funext i
    rw [congrFun node247_sources i]
  rw [h]
  exact node247_value args

theorem node248_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs248 i)) node248.formula =
      eval args node248.meaning := by
  intro args
  rfl

theorem node248_sources :
    (fun i => table (node248.sources i)) = sourceExprs248 := by
  funext i
  fin_cases i <;> rfl

theorem node248_local (args : Fin 3 → ℕ) :
    node248.evaluate (fun r => eval args (table r)) = eval args node248.meaning := by
  change eval (fun i => eval args (table (node248.sources i))) node248.formula = _
  have h : (fun i => eval args (table (node248.sources i))) =
      (fun i => eval args (sourceExprs248 i)) := by
    funext i
    rw [congrFun node248_sources i]
  rw [h]
  exact node248_value args

theorem node249_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs249 i)) node249.formula =
      eval args node249.meaning := by
  intro args
  rfl

theorem node249_sources :
    (fun i => table (node249.sources i)) = sourceExprs249 := by
  funext i
  fin_cases i <;> rfl

theorem node249_local (args : Fin 3 → ℕ) :
    node249.evaluate (fun r => eval args (table r)) = eval args node249.meaning := by
  change eval (fun i => eval args (table (node249.sources i))) node249.formula = _
  have h : (fun i => eval args (table (node249.sources i))) =
      (fun i => eval args (sourceExprs249 i)) := by
    funext i
    rw [congrFun node249_sources i]
  rw [h]
  exact node249_value args

theorem node250_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs250 i)) node250.formula =
      eval args node250.meaning := by
  intro args
  rfl

theorem node250_sources :
    (fun i => table (node250.sources i)) = sourceExprs250 := by
  funext i
  fin_cases i <;> rfl

theorem node250_local (args : Fin 3 → ℕ) :
    node250.evaluate (fun r => eval args (table r)) = eval args node250.meaning := by
  change eval (fun i => eval args (table (node250.sources i))) node250.formula = _
  have h : (fun i => eval args (table (node250.sources i))) =
      (fun i => eval args (sourceExprs250 i)) := by
    funext i
    rw [congrFun node250_sources i]
  rw [h]
  exact node250_value args

theorem node251_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs251 i)) node251.formula =
      eval args node251.meaning := by
  intro args
  rfl

theorem node251_sources :
    (fun i => table (node251.sources i)) = sourceExprs251 := by
  funext i
  fin_cases i <;> rfl

theorem node251_local (args : Fin 3 → ℕ) :
    node251.evaluate (fun r => eval args (table r)) = eval args node251.meaning := by
  change eval (fun i => eval args (table (node251.sources i))) node251.formula = _
  have h : (fun i => eval args (table (node251.sources i))) =
      (fun i => eval args (sourceExprs251 i)) := by
    funext i
    rw [congrFun node251_sources i]
  rw [h]
  exact node251_value args

theorem node252_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs252 i)) node252.formula =
      eval args node252.meaning := by
  intro args
  rfl

theorem node252_sources :
    (fun i => table (node252.sources i)) = sourceExprs252 := by
  funext i
  fin_cases i <;> rfl

theorem node252_local (args : Fin 3 → ℕ) :
    node252.evaluate (fun r => eval args (table r)) = eval args node252.meaning := by
  change eval (fun i => eval args (table (node252.sources i))) node252.formula = _
  have h : (fun i => eval args (table (node252.sources i))) =
      (fun i => eval args (sourceExprs252 i)) := by
    funext i
    rw [congrFun node252_sources i]
  rw [h]
  exact node252_value args

theorem node253_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs253 i)) node253.formula =
      eval args node253.meaning := by
  intro args
  rfl

theorem node253_sources :
    (fun i => table (node253.sources i)) = sourceExprs253 := by
  funext i
  fin_cases i <;> rfl

theorem node253_local (args : Fin 3 → ℕ) :
    node253.evaluate (fun r => eval args (table r)) = eval args node253.meaning := by
  change eval (fun i => eval args (table (node253.sources i))) node253.formula = _
  have h : (fun i => eval args (table (node253.sources i))) =
      (fun i => eval args (sourceExprs253 i)) := by
    funext i
    rw [congrFun node253_sources i]
  rw [h]
  exact node253_value args

theorem node254_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs254 i)) node254.formula =
      eval args node254.meaning := by
  intro args
  rfl

theorem node254_sources :
    (fun i => table (node254.sources i)) = sourceExprs254 := by
  funext i
  fin_cases i <;> rfl

theorem node254_local (args : Fin 3 → ℕ) :
    node254.evaluate (fun r => eval args (table r)) = eval args node254.meaning := by
  change eval (fun i => eval args (table (node254.sources i))) node254.formula = _
  have h : (fun i => eval args (table (node254.sources i))) =
      (fun i => eval args (sourceExprs254 i)) := by
    funext i
    rw [congrFun node254_sources i]
  rw [h]
  exact node254_value args

theorem node255_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs255 i)) node255.formula =
      eval args node255.meaning := by
  intro args
  rfl

theorem node255_sources :
    (fun i => table (node255.sources i)) = sourceExprs255 := by
  funext i
  fin_cases i <;> rfl

theorem node255_local (args : Fin 3 → ℕ) :
    node255.evaluate (fun r => eval args (table r)) = eval args node255.meaning := by
  change eval (fun i => eval args (table (node255.sources i))) node255.formula = _
  have h : (fun i => eval args (table (node255.sources i))) =
      (fun i => eval args (sourceExprs255 i)) := by
    funext i
    rw [congrFun node255_sources i]
  rw [h]
  exact node255_value args

theorem node256_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs256 i)) node256.formula =
      eval args node256.meaning := by
  intro args
  rfl

theorem node256_sources :
    (fun i => table (node256.sources i)) = sourceExprs256 := by
  funext i
  fin_cases i <;> rfl

theorem node256_local (args : Fin 3 → ℕ) :
    node256.evaluate (fun r => eval args (table r)) = eval args node256.meaning := by
  change eval (fun i => eval args (table (node256.sources i))) node256.formula = _
  have h : (fun i => eval args (table (node256.sources i))) =
      (fun i => eval args (sourceExprs256 i)) := by
    funext i
    rw [congrFun node256_sources i]
  rw [h]
  exact node256_value args

theorem node257_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs257 i)) node257.formula =
      eval args node257.meaning := by
  intro args
  rfl

theorem node257_sources :
    (fun i => table (node257.sources i)) = sourceExprs257 := by
  funext i
  fin_cases i <;> rfl

theorem node257_local (args : Fin 3 → ℕ) :
    node257.evaluate (fun r => eval args (table r)) = eval args node257.meaning := by
  change eval (fun i => eval args (table (node257.sources i))) node257.formula = _
  have h : (fun i => eval args (table (node257.sources i))) =
      (fun i => eval args (sourceExprs257 i)) := by
    funext i
    rw [congrFun node257_sources i]
  rw [h]
  exact node257_value args

theorem node258_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs258 i)) node258.formula =
      eval args node258.meaning := by
  intro args
  rfl

theorem node258_sources :
    (fun i => table (node258.sources i)) = sourceExprs258 := by
  funext i
  fin_cases i <;> rfl

theorem node258_local (args : Fin 3 → ℕ) :
    node258.evaluate (fun r => eval args (table r)) = eval args node258.meaning := by
  change eval (fun i => eval args (table (node258.sources i))) node258.formula = _
  have h : (fun i => eval args (table (node258.sources i))) =
      (fun i => eval args (sourceExprs258 i)) := by
    funext i
    rw [congrFun node258_sources i]
  rw [h]
  exact node258_value args

theorem node259_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs259 i)) node259.formula =
      eval args node259.meaning := by
  intro args
  rfl

theorem node259_sources :
    (fun i => table (node259.sources i)) = sourceExprs259 := by
  funext i
  fin_cases i <;> rfl

theorem node259_local (args : Fin 3 → ℕ) :
    node259.evaluate (fun r => eval args (table r)) = eval args node259.meaning := by
  change eval (fun i => eval args (table (node259.sources i))) node259.formula = _
  have h : (fun i => eval args (table (node259.sources i))) =
      (fun i => eval args (sourceExprs259 i)) := by
    funext i
    rw [congrFun node259_sources i]
  rw [h]
  exact node259_value args

theorem node260_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs260 i)) node260.formula =
      eval args node260.meaning := by
  intro args
  rfl

theorem node260_sources :
    (fun i => table (node260.sources i)) = sourceExprs260 := by
  funext i
  fin_cases i <;> rfl

theorem node260_local (args : Fin 3 → ℕ) :
    node260.evaluate (fun r => eval args (table r)) = eval args node260.meaning := by
  change eval (fun i => eval args (table (node260.sources i))) node260.formula = _
  have h : (fun i => eval args (table (node260.sources i))) =
      (fun i => eval args (sourceExprs260 i)) := by
    funext i
    rw [congrFun node260_sources i]
  rw [h]
  exact node260_value args

theorem node261_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs261 i)) node261.formula =
      eval args node261.meaning := by
  intro args
  rfl

theorem node261_sources :
    (fun i => table (node261.sources i)) = sourceExprs261 := by
  funext i
  fin_cases i <;> rfl

theorem node261_local (args : Fin 3 → ℕ) :
    node261.evaluate (fun r => eval args (table r)) = eval args node261.meaning := by
  change eval (fun i => eval args (table (node261.sources i))) node261.formula = _
  have h : (fun i => eval args (table (node261.sources i))) =
      (fun i => eval args (sourceExprs261 i)) := by
    funext i
    rw [congrFun node261_sources i]
  rw [h]
  exact node261_value args

theorem node262_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs262 i)) node262.formula =
      eval args node262.meaning := by
  intro args
  rfl

theorem node262_sources :
    (fun i => table (node262.sources i)) = sourceExprs262 := by
  funext i
  fin_cases i <;> rfl

theorem node262_local (args : Fin 3 → ℕ) :
    node262.evaluate (fun r => eval args (table r)) = eval args node262.meaning := by
  change eval (fun i => eval args (table (node262.sources i))) node262.formula = _
  have h : (fun i => eval args (table (node262.sources i))) =
      (fun i => eval args (sourceExprs262 i)) := by
    funext i
    rw [congrFun node262_sources i]
  rw [h]
  exact node262_value args

theorem node263_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs263 i)) node263.formula =
      eval args node263.meaning := by
  intro args
  rfl

theorem node263_sources :
    (fun i => table (node263.sources i)) = sourceExprs263 := by
  funext i
  fin_cases i <;> rfl

theorem node263_local (args : Fin 3 → ℕ) :
    node263.evaluate (fun r => eval args (table r)) = eval args node263.meaning := by
  change eval (fun i => eval args (table (node263.sources i))) node263.formula = _
  have h : (fun i => eval args (table (node263.sources i))) =
      (fun i => eval args (sourceExprs263 i)) := by
    funext i
    rw [congrFun node263_sources i]
  rw [h]
  exact node263_value args

theorem node264_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs264 i)) node264.formula =
      eval args node264.meaning := by
  intro args
  rfl

theorem node264_sources :
    (fun i => table (node264.sources i)) = sourceExprs264 := by
  funext i
  fin_cases i <;> rfl

theorem node264_local (args : Fin 3 → ℕ) :
    node264.evaluate (fun r => eval args (table r)) = eval args node264.meaning := by
  change eval (fun i => eval args (table (node264.sources i))) node264.formula = _
  have h : (fun i => eval args (table (node264.sources i))) =
      (fun i => eval args (sourceExprs264 i)) := by
    funext i
    rw [congrFun node264_sources i]
  rw [h]
  exact node264_value args

theorem node265_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs265 i)) node265.formula =
      eval args node265.meaning := by
  intro args
  rfl

theorem node265_sources :
    (fun i => table (node265.sources i)) = sourceExprs265 := by
  funext i
  fin_cases i <;> rfl

theorem node265_local (args : Fin 3 → ℕ) :
    node265.evaluate (fun r => eval args (table r)) = eval args node265.meaning := by
  change eval (fun i => eval args (table (node265.sources i))) node265.formula = _
  have h : (fun i => eval args (table (node265.sources i))) =
      (fun i => eval args (sourceExprs265 i)) := by
    funext i
    rw [congrFun node265_sources i]
  rw [h]
  exact node265_value args

theorem node266_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs266 i)) node266.formula =
      eval args node266.meaning := by
  intro args
  rfl

theorem node266_sources :
    (fun i => table (node266.sources i)) = sourceExprs266 := by
  funext i
  fin_cases i <;> rfl

theorem node266_local (args : Fin 3 → ℕ) :
    node266.evaluate (fun r => eval args (table r)) = eval args node266.meaning := by
  change eval (fun i => eval args (table (node266.sources i))) node266.formula = _
  have h : (fun i => eval args (table (node266.sources i))) =
      (fun i => eval args (sourceExprs266 i)) := by
    funext i
    rw [congrFun node266_sources i]
  rw [h]
  exact node266_value args

theorem node267_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs267 i)) node267.formula =
      eval args node267.meaning := by
  intro args
  rfl

theorem node267_sources :
    (fun i => table (node267.sources i)) = sourceExprs267 := by
  funext i
  fin_cases i <;> rfl

theorem node267_local (args : Fin 3 → ℕ) :
    node267.evaluate (fun r => eval args (table r)) = eval args node267.meaning := by
  change eval (fun i => eval args (table (node267.sources i))) node267.formula = _
  have h : (fun i => eval args (table (node267.sources i))) =
      (fun i => eval args (sourceExprs267 i)) := by
    funext i
    rw [congrFun node267_sources i]
  rw [h]
  exact node267_value args

theorem node268_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs268 i)) node268.formula =
      eval args node268.meaning := by
  intro args
  rfl

theorem node268_sources :
    (fun i => table (node268.sources i)) = sourceExprs268 := by
  funext i
  fin_cases i <;> rfl

theorem node268_local (args : Fin 3 → ℕ) :
    node268.evaluate (fun r => eval args (table r)) = eval args node268.meaning := by
  change eval (fun i => eval args (table (node268.sources i))) node268.formula = _
  have h : (fun i => eval args (table (node268.sources i))) =
      (fun i => eval args (sourceExprs268 i)) := by
    funext i
    rw [congrFun node268_sources i]
  rw [h]
  exact node268_value args

theorem node269_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs269 i)) node269.formula =
      eval args node269.meaning := by
  intro args
  rfl

theorem node269_sources :
    (fun i => table (node269.sources i)) = sourceExprs269 := by
  funext i
  fin_cases i <;> rfl

theorem node269_local (args : Fin 3 → ℕ) :
    node269.evaluate (fun r => eval args (table r)) = eval args node269.meaning := by
  change eval (fun i => eval args (table (node269.sources i))) node269.formula = _
  have h : (fun i => eval args (table (node269.sources i))) =
      (fun i => eval args (sourceExprs269 i)) := by
    funext i
    rw [congrFun node269_sources i]
  rw [h]
  exact node269_value args

theorem node270_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs270 i)) node270.formula =
      eval args node270.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning267 ≤ eval args meaning268 then 1 else 0 : ℕ) then eval args meaning254 else eval args meaning265) = (if eval args meaning267 ≤ eval args meaning268 then eval args meaning254 else eval args meaning265)
  exact select_flag_value _ _ _ _

theorem node270_sources :
    (fun i => table (node270.sources i)) = sourceExprs270 := by
  funext i
  fin_cases i <;> rfl

theorem node270_local (args : Fin 3 → ℕ) :
    node270.evaluate (fun r => eval args (table r)) = eval args node270.meaning := by
  change eval (fun i => eval args (table (node270.sources i))) node270.formula = _
  have h : (fun i => eval args (table (node270.sources i))) =
      (fun i => eval args (sourceExprs270 i)) := by
    funext i
    rw [congrFun node270_sources i]
  rw [h]
  exact node270_value args

theorem node271_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs271 i)) node271.formula =
      eval args node271.meaning := by
  intro args
  rfl

theorem node271_sources :
    (fun i => table (node271.sources i)) = sourceExprs271 := by
  funext i
  fin_cases i <;> rfl

theorem node271_local (args : Fin 3 → ℕ) :
    node271.evaluate (fun r => eval args (table r)) = eval args node271.meaning := by
  change eval (fun i => eval args (table (node271.sources i))) node271.formula = _
  have h : (fun i => eval args (table (node271.sources i))) =
      (fun i => eval args (sourceExprs271 i)) := by
    funext i
    rw [congrFun node271_sources i]
  rw [h]
  exact node271_value args

theorem node272_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs272 i)) node272.formula =
      eval args node272.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning267 ≤ eval args meaning268 then 1 else 0 : ℕ) then eval args meaning255 else eval args meaning266) = (if eval args meaning267 ≤ eval args meaning268 then eval args meaning255 else eval args meaning266)
  exact select_flag_value _ _ _ _

theorem node272_sources :
    (fun i => table (node272.sources i)) = sourceExprs272 := by
  funext i
  fin_cases i <;> rfl

theorem node272_local (args : Fin 3 → ℕ) :
    node272.evaluate (fun r => eval args (table r)) = eval args node272.meaning := by
  change eval (fun i => eval args (table (node272.sources i))) node272.formula = _
  have h : (fun i => eval args (table (node272.sources i))) =
      (fun i => eval args (sourceExprs272 i)) := by
    funext i
    rw [congrFun node272_sources i]
  rw [h]
  exact node272_value args

end SchurFormal.NativeSchedule.Circuit
