module
public import Schur.NativeScheduleCircuitData
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem node63_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs63 i)) node63.formula =
      eval args node63.meaning := by
  intro args
  rfl

theorem node63_sources :
    (fun i => table (node63.sources i)) = sourceExprs63 := by
  funext i
  fin_cases i <;> rfl

theorem node63_local (args : Fin 3 → ℕ) :
    node63.evaluate (fun r => eval args (table r)) = eval args node63.meaning := by
  change eval (fun i => eval args (table (node63.sources i))) node63.formula = _
  have h : (fun i => eval args (table (node63.sources i))) =
      (fun i => eval args (sourceExprs63 i)) := by
    funext i
    rw [congrFun node63_sources i]
  rw [h]
  exact node63_value args

theorem node64_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs64 i)) node64.formula =
      eval args node64.meaning := by
  intro args
  rfl

theorem node64_sources :
    (fun i => table (node64.sources i)) = sourceExprs64 := by
  funext i
  fin_cases i <;> rfl

theorem node64_local (args : Fin 3 → ℕ) :
    node64.evaluate (fun r => eval args (table r)) = eval args node64.meaning := by
  change eval (fun i => eval args (table (node64.sources i))) node64.formula = _
  have h : (fun i => eval args (table (node64.sources i))) =
      (fun i => eval args (sourceExprs64 i)) := by
    funext i
    rw [congrFun node64_sources i]
  rw [h]
  exact node64_value args

theorem node65_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs65 i)) node65.formula =
      eval args node65.meaning := by
  intro args
  rfl

theorem node65_sources :
    (fun i => table (node65.sources i)) = sourceExprs65 := by
  funext i
  fin_cases i <;> rfl

theorem node65_local (args : Fin 3 → ℕ) :
    node65.evaluate (fun r => eval args (table r)) = eval args node65.meaning := by
  change eval (fun i => eval args (table (node65.sources i))) node65.formula = _
  have h : (fun i => eval args (table (node65.sources i))) =
      (fun i => eval args (sourceExprs65 i)) := by
    funext i
    rw [congrFun node65_sources i]
  rw [h]
  exact node65_value args

theorem node66_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs66 i)) node66.formula =
      eval args node66.meaning := by
  intro args
  rfl

theorem node66_sources :
    (fun i => table (node66.sources i)) = sourceExprs66 := by
  funext i
  fin_cases i <;> rfl

theorem node66_local (args : Fin 3 → ℕ) :
    node66.evaluate (fun r => eval args (table r)) = eval args node66.meaning := by
  change eval (fun i => eval args (table (node66.sources i))) node66.formula = _
  have h : (fun i => eval args (table (node66.sources i))) =
      (fun i => eval args (sourceExprs66 i)) := by
    funext i
    rw [congrFun node66_sources i]
  rw [h]
  exact node66_value args

theorem node67_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs67 i)) node67.formula =
      eval args node67.meaning := by
  intro args
  rfl

theorem node67_sources :
    (fun i => table (node67.sources i)) = sourceExprs67 := by
  funext i
  fin_cases i <;> rfl

theorem node67_local (args : Fin 3 → ℕ) :
    node67.evaluate (fun r => eval args (table r)) = eval args node67.meaning := by
  change eval (fun i => eval args (table (node67.sources i))) node67.formula = _
  have h : (fun i => eval args (table (node67.sources i))) =
      (fun i => eval args (sourceExprs67 i)) := by
    funext i
    rw [congrFun node67_sources i]
  rw [h]
  exact node67_value args

theorem node68_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs68 i)) node68.formula =
      eval args node68.meaning := by
  intro args
  rfl

theorem node68_sources :
    (fun i => table (node68.sources i)) = sourceExprs68 := by
  funext i
  fin_cases i <;> rfl

theorem node68_local (args : Fin 3 → ℕ) :
    node68.evaluate (fun r => eval args (table r)) = eval args node68.meaning := by
  change eval (fun i => eval args (table (node68.sources i))) node68.formula = _
  have h : (fun i => eval args (table (node68.sources i))) =
      (fun i => eval args (sourceExprs68 i)) := by
    funext i
    rw [congrFun node68_sources i]
  rw [h]
  exact node68_value args

theorem node69_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs69 i)) node69.formula =
      eval args node69.meaning := by
  intro args
  rfl

theorem node69_sources :
    (fun i => table (node69.sources i)) = sourceExprs69 := by
  funext i
  fin_cases i <;> rfl

theorem node69_local (args : Fin 3 → ℕ) :
    node69.evaluate (fun r => eval args (table r)) = eval args node69.meaning := by
  change eval (fun i => eval args (table (node69.sources i))) node69.formula = _
  have h : (fun i => eval args (table (node69.sources i))) =
      (fun i => eval args (sourceExprs69 i)) := by
    funext i
    rw [congrFun node69_sources i]
  rw [h]
  exact node69_value args

theorem node70_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs70 i)) node70.formula =
      eval args node70.meaning := by
  intro args
  rfl

theorem node70_sources :
    (fun i => table (node70.sources i)) = sourceExprs70 := by
  funext i
  fin_cases i <;> rfl

theorem node70_local (args : Fin 3 → ℕ) :
    node70.evaluate (fun r => eval args (table r)) = eval args node70.meaning := by
  change eval (fun i => eval args (table (node70.sources i))) node70.formula = _
  have h : (fun i => eval args (table (node70.sources i))) =
      (fun i => eval args (sourceExprs70 i)) := by
    funext i
    rw [congrFun node70_sources i]
  rw [h]
  exact node70_value args

theorem node71_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs71 i)) node71.formula =
      eval args node71.meaning := by
  intro args
  rfl

theorem node71_sources :
    (fun i => table (node71.sources i)) = sourceExprs71 := by
  funext i
  fin_cases i <;> rfl

theorem node71_local (args : Fin 3 → ℕ) :
    node71.evaluate (fun r => eval args (table r)) = eval args node71.meaning := by
  change eval (fun i => eval args (table (node71.sources i))) node71.formula = _
  have h : (fun i => eval args (table (node71.sources i))) =
      (fun i => eval args (sourceExprs71 i)) := by
    funext i
    rw [congrFun node71_sources i]
  rw [h]
  exact node71_value args

theorem node72_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs72 i)) node72.formula =
      eval args node72.meaning := by
  intro args
  rfl

theorem node72_sources :
    (fun i => table (node72.sources i)) = sourceExprs72 := by
  funext i
  fin_cases i <;> rfl

theorem node72_local (args : Fin 3 → ℕ) :
    node72.evaluate (fun r => eval args (table r)) = eval args node72.meaning := by
  change eval (fun i => eval args (table (node72.sources i))) node72.formula = _
  have h : (fun i => eval args (table (node72.sources i))) =
      (fun i => eval args (sourceExprs72 i)) := by
    funext i
    rw [congrFun node72_sources i]
  rw [h]
  exact node72_value args

theorem node73_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs73 i)) node73.formula =
      eval args node73.meaning := by
  intro args
  rfl

theorem node73_sources :
    (fun i => table (node73.sources i)) = sourceExprs73 := by
  funext i
  fin_cases i <;> rfl

theorem node73_local (args : Fin 3 → ℕ) :
    node73.evaluate (fun r => eval args (table r)) = eval args node73.meaning := by
  change eval (fun i => eval args (table (node73.sources i))) node73.formula = _
  have h : (fun i => eval args (table (node73.sources i))) =
      (fun i => eval args (sourceExprs73 i)) := by
    funext i
    rw [congrFun node73_sources i]
  rw [h]
  exact node73_value args

theorem node74_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs74 i)) node74.formula =
      eval args node74.meaning := by
  intro args
  rfl

theorem node74_sources :
    (fun i => table (node74.sources i)) = sourceExprs74 := by
  funext i
  fin_cases i <;> rfl

theorem node74_local (args : Fin 3 → ℕ) :
    node74.evaluate (fun r => eval args (table r)) = eval args node74.meaning := by
  change eval (fun i => eval args (table (node74.sources i))) node74.formula = _
  have h : (fun i => eval args (table (node74.sources i))) =
      (fun i => eval args (sourceExprs74 i)) := by
    funext i
    rw [congrFun node74_sources i]
  rw [h]
  exact node74_value args

theorem node75_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs75 i)) node75.formula =
      eval args node75.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning72 ≤ eval args meaning73 then 1 else 0 : ℕ) then eval args meaning7 else eval args meaning70) = (if eval args meaning72 ≤ eval args meaning73 then eval args meaning7 else eval args meaning70)
  exact select_flag_value _ _ _ _

theorem node75_sources :
    (fun i => table (node75.sources i)) = sourceExprs75 := by
  funext i
  fin_cases i <;> rfl

theorem node75_local (args : Fin 3 → ℕ) :
    node75.evaluate (fun r => eval args (table r)) = eval args node75.meaning := by
  change eval (fun i => eval args (table (node75.sources i))) node75.formula = _
  have h : (fun i => eval args (table (node75.sources i))) =
      (fun i => eval args (sourceExprs75 i)) := by
    funext i
    rw [congrFun node75_sources i]
  rw [h]
  exact node75_value args

theorem node76_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs76 i)) node76.formula =
      eval args node76.meaning := by
  intro args
  rfl

theorem node76_sources :
    (fun i => table (node76.sources i)) = sourceExprs76 := by
  funext i
  fin_cases i <;> rfl

theorem node76_local (args : Fin 3 → ℕ) :
    node76.evaluate (fun r => eval args (table r)) = eval args node76.meaning := by
  change eval (fun i => eval args (table (node76.sources i))) node76.formula = _
  have h : (fun i => eval args (table (node76.sources i))) =
      (fun i => eval args (sourceExprs76 i)) := by
    funext i
    rw [congrFun node76_sources i]
  rw [h]
  exact node76_value args

theorem node77_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs77 i)) node77.formula =
      eval args node77.meaning := by
  intro args
  change (if 1 ≤ (if eval args meaning72 ≤ eval args meaning73 then 1 else 0 : ℕ) then eval args meaning64 else eval args meaning71) = (if eval args meaning72 ≤ eval args meaning73 then eval args meaning64 else eval args meaning71)
  exact select_flag_value _ _ _ _

theorem node77_sources :
    (fun i => table (node77.sources i)) = sourceExprs77 := by
  funext i
  fin_cases i <;> rfl

theorem node77_local (args : Fin 3 → ℕ) :
    node77.evaluate (fun r => eval args (table r)) = eval args node77.meaning := by
  change eval (fun i => eval args (table (node77.sources i))) node77.formula = _
  have h : (fun i => eval args (table (node77.sources i))) =
      (fun i => eval args (sourceExprs77 i)) := by
    funext i
    rw [congrFun node77_sources i]
  rw [h]
  exact node77_value args

theorem node78_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs78 i)) node78.formula =
      eval args node78.meaning := by
  intro args
  rfl

theorem node78_sources :
    (fun i => table (node78.sources i)) = sourceExprs78 := by
  funext i
  fin_cases i <;> rfl

theorem node78_local (args : Fin 3 → ℕ) :
    node78.evaluate (fun r => eval args (table r)) = eval args node78.meaning := by
  change eval (fun i => eval args (table (node78.sources i))) node78.formula = _
  have h : (fun i => eval args (table (node78.sources i))) =
      (fun i => eval args (sourceExprs78 i)) := by
    funext i
    rw [congrFun node78_sources i]
  rw [h]
  exact node78_value args

theorem node79_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs79 i)) node79.formula =
      eval args node79.meaning := by
  intro args
  rfl

theorem node79_sources :
    (fun i => table (node79.sources i)) = sourceExprs79 := by
  funext i
  fin_cases i <;> rfl

theorem node79_local (args : Fin 3 → ℕ) :
    node79.evaluate (fun r => eval args (table r)) = eval args node79.meaning := by
  change eval (fun i => eval args (table (node79.sources i))) node79.formula = _
  have h : (fun i => eval args (table (node79.sources i))) =
      (fun i => eval args (sourceExprs79 i)) := by
    funext i
    rw [congrFun node79_sources i]
  rw [h]
  exact node79_value args

theorem node80_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs80 i)) node80.formula =
      eval args node80.meaning := by
  intro args
  rfl

theorem node80_sources :
    (fun i => table (node80.sources i)) = sourceExprs80 := by
  funext i
  fin_cases i <;> rfl

theorem node80_local (args : Fin 3 → ℕ) :
    node80.evaluate (fun r => eval args (table r)) = eval args node80.meaning := by
  change eval (fun i => eval args (table (node80.sources i))) node80.formula = _
  have h : (fun i => eval args (table (node80.sources i))) =
      (fun i => eval args (sourceExprs80 i)) := by
    funext i
    rw [congrFun node80_sources i]
  rw [h]
  exact node80_value args

theorem node81_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs81 i)) node81.formula =
      eval args node81.meaning := by
  intro args
  rfl

theorem node81_sources :
    (fun i => table (node81.sources i)) = sourceExprs81 := by
  funext i
  fin_cases i <;> rfl

theorem node81_local (args : Fin 3 → ℕ) :
    node81.evaluate (fun r => eval args (table r)) = eval args node81.meaning := by
  change eval (fun i => eval args (table (node81.sources i))) node81.formula = _
  have h : (fun i => eval args (table (node81.sources i))) =
      (fun i => eval args (sourceExprs81 i)) := by
    funext i
    rw [congrFun node81_sources i]
  rw [h]
  exact node81_value args

theorem node82_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs82 i)) node82.formula =
      eval args node82.meaning := by
  intro args
  rfl

theorem node82_sources :
    (fun i => table (node82.sources i)) = sourceExprs82 := by
  funext i
  fin_cases i <;> rfl

theorem node82_local (args : Fin 3 → ℕ) :
    node82.evaluate (fun r => eval args (table r)) = eval args node82.meaning := by
  change eval (fun i => eval args (table (node82.sources i))) node82.formula = _
  have h : (fun i => eval args (table (node82.sources i))) =
      (fun i => eval args (sourceExprs82 i)) := by
    funext i
    rw [congrFun node82_sources i]
  rw [h]
  exact node82_value args

theorem node83_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs83 i)) node83.formula =
      eval args node83.meaning := by
  intro args
  rfl

theorem node83_sources :
    (fun i => table (node83.sources i)) = sourceExprs83 := by
  funext i
  fin_cases i <;> rfl

theorem node83_local (args : Fin 3 → ℕ) :
    node83.evaluate (fun r => eval args (table r)) = eval args node83.meaning := by
  change eval (fun i => eval args (table (node83.sources i))) node83.formula = _
  have h : (fun i => eval args (table (node83.sources i))) =
      (fun i => eval args (sourceExprs83 i)) := by
    funext i
    rw [congrFun node83_sources i]
  rw [h]
  exact node83_value args

theorem node84_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs84 i)) node84.formula =
      eval args node84.meaning := by
  intro args
  rfl

theorem node84_sources :
    (fun i => table (node84.sources i)) = sourceExprs84 := by
  funext i
  fin_cases i <;> rfl

theorem node84_local (args : Fin 3 → ℕ) :
    node84.evaluate (fun r => eval args (table r)) = eval args node84.meaning := by
  change eval (fun i => eval args (table (node84.sources i))) node84.formula = _
  have h : (fun i => eval args (table (node84.sources i))) =
      (fun i => eval args (sourceExprs84 i)) := by
    funext i
    rw [congrFun node84_sources i]
  rw [h]
  exact node84_value args

theorem node85_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs85 i)) node85.formula =
      eval args node85.meaning := by
  intro args
  rfl

theorem node85_sources :
    (fun i => table (node85.sources i)) = sourceExprs85 := by
  funext i
  fin_cases i <;> rfl

theorem node85_local (args : Fin 3 → ℕ) :
    node85.evaluate (fun r => eval args (table r)) = eval args node85.meaning := by
  change eval (fun i => eval args (table (node85.sources i))) node85.formula = _
  have h : (fun i => eval args (table (node85.sources i))) =
      (fun i => eval args (sourceExprs85 i)) := by
    funext i
    rw [congrFun node85_sources i]
  rw [h]
  exact node85_value args

theorem node86_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs86 i)) node86.formula =
      eval args node86.meaning := by
  intro args
  rfl

theorem node86_sources :
    (fun i => table (node86.sources i)) = sourceExprs86 := by
  funext i
  fin_cases i <;> rfl

theorem node86_local (args : Fin 3 → ℕ) :
    node86.evaluate (fun r => eval args (table r)) = eval args node86.meaning := by
  change eval (fun i => eval args (table (node86.sources i))) node86.formula = _
  have h : (fun i => eval args (table (node86.sources i))) =
      (fun i => eval args (sourceExprs86 i)) := by
    funext i
    rw [congrFun node86_sources i]
  rw [h]
  exact node86_value args

theorem node87_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs87 i)) node87.formula =
      eval args node87.meaning := by
  intro args
  rfl

theorem node87_sources :
    (fun i => table (node87.sources i)) = sourceExprs87 := by
  funext i
  fin_cases i <;> rfl

theorem node87_local (args : Fin 3 → ℕ) :
    node87.evaluate (fun r => eval args (table r)) = eval args node87.meaning := by
  change eval (fun i => eval args (table (node87.sources i))) node87.formula = _
  have h : (fun i => eval args (table (node87.sources i))) =
      (fun i => eval args (sourceExprs87 i)) := by
    funext i
    rw [congrFun node87_sources i]
  rw [h]
  exact node87_value args

theorem node88_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs88 i)) node88.formula =
      eval args node88.meaning := by
  intro args
  rfl

theorem node88_sources :
    (fun i => table (node88.sources i)) = sourceExprs88 := by
  funext i
  fin_cases i <;> rfl

theorem node88_local (args : Fin 3 → ℕ) :
    node88.evaluate (fun r => eval args (table r)) = eval args node88.meaning := by
  change eval (fun i => eval args (table (node88.sources i))) node88.formula = _
  have h : (fun i => eval args (table (node88.sources i))) =
      (fun i => eval args (sourceExprs88 i)) := by
    funext i
    rw [congrFun node88_sources i]
  rw [h]
  exact node88_value args

theorem node89_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs89 i)) node89.formula =
      eval args node89.meaning := by
  intro args
  rfl

theorem node89_sources :
    (fun i => table (node89.sources i)) = sourceExprs89 := by
  funext i
  fin_cases i <;> rfl

theorem node89_local (args : Fin 3 → ℕ) :
    node89.evaluate (fun r => eval args (table r)) = eval args node89.meaning := by
  change eval (fun i => eval args (table (node89.sources i))) node89.formula = _
  have h : (fun i => eval args (table (node89.sources i))) =
      (fun i => eval args (sourceExprs89 i)) := by
    funext i
    rw [congrFun node89_sources i]
  rw [h]
  exact node89_value args

theorem node90_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs90 i)) node90.formula =
      eval args node90.meaning := by
  intro args
  rfl

theorem node90_sources :
    (fun i => table (node90.sources i)) = sourceExprs90 := by
  funext i
  fin_cases i <;> rfl

theorem node90_local (args : Fin 3 → ℕ) :
    node90.evaluate (fun r => eval args (table r)) = eval args node90.meaning := by
  change eval (fun i => eval args (table (node90.sources i))) node90.formula = _
  have h : (fun i => eval args (table (node90.sources i))) =
      (fun i => eval args (sourceExprs90 i)) := by
    funext i
    rw [congrFun node90_sources i]
  rw [h]
  exact node90_value args

theorem node91_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs91 i)) node91.formula =
      eval args node91.meaning := by
  intro args
  rfl

theorem node91_sources :
    (fun i => table (node91.sources i)) = sourceExprs91 := by
  funext i
  fin_cases i <;> rfl

theorem node91_local (args : Fin 3 → ℕ) :
    node91.evaluate (fun r => eval args (table r)) = eval args node91.meaning := by
  change eval (fun i => eval args (table (node91.sources i))) node91.formula = _
  have h : (fun i => eval args (table (node91.sources i))) =
      (fun i => eval args (sourceExprs91 i)) := by
    funext i
    rw [congrFun node91_sources i]
  rw [h]
  exact node91_value args

theorem node92_value : ∀ args : Fin 3 → ℕ,
    eval (fun i => eval args (sourceExprs92 i)) node92.formula =
      eval args node92.meaning := by
  intro args
  rfl

theorem node92_sources :
    (fun i => table (node92.sources i)) = sourceExprs92 := by
  funext i
  fin_cases i <;> rfl

theorem node92_local (args : Fin 3 → ℕ) :
    node92.evaluate (fun r => eval args (table r)) = eval args node92.meaning := by
  change eval (fun i => eval args (table (node92.sources i))) node92.formula = _
  have h : (fun i => eval args (table (node92.sources i))) =
      (fun i => eval args (sourceExprs92 i)) := by
    funext i
    rw [congrFun node92_sources i]
  rw [h]
  exact node92_value args

end SchurFormal.NativeSchedule.Circuit
