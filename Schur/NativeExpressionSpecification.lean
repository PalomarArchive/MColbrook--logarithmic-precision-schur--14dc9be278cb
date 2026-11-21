module
public import Schur.NativeExpression
public section
namespace SchurFormal.NativeControl.Expr
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/- Safety and cost specifications for the compiler. Native root and power
routines remain the checked finite programs. These functions are proof data. -/
@[expose] noncomputable def Safe (args : Fin 3 → ℕ) : Expr → Prop
  | .input _ => True
  | .literal _ => True
  | .add p q => Safe args p ∧ Safe args q
  | .sub p q => Safe args p ∧ Safe args q
  | .mul p q => Safe args p ∧ Safe args q
  | .power _ p => Safe args p
  | .chooseLE p q yes no => Safe args p ∧ Safe args q ∧ Safe args yes ∧ Safe args no
  | .powerTwo p => Safe args p
  | .ceilingSquareRoot p => Safe args p ∧ 0 < eval args p
  | .rootExponent k num den =>
      Safe args num ∧ Safe args den ∧ 0 < k ∧ 0 < eval args num ∧ 0 < eval args den

@[expose] noncomputable def cost (args : Fin 3 → ℕ) : Expr → ℕ
  | .input _ => 64
  | .literal _ => 64
  | .add p q => cost args p + cost args q + 64
  | .sub p q => cost args p + cost args q + 64
  | .mul p q => cost args p + cost args q + 64
  | .power k p => cost args p + k + 64
  | .chooseLE p q yes no =>
      cost args p + cost args q + cost args yes + cost args no + 64
  | .powerTwo p => cost args p + (3*eval args p+5) + 64
  | .ceilingSquareRoot p => cost args p + (8*Nat.log2 (eval args p)+16) + 64
  | .rootExponent k num den =>
      cost args num + cost args den +
        (4*SelectorVM.rationalRootExponent (eval args num) (eval args den) k+6) + 64

theorem cost_ge_sixty_four (args : Fin 3 → ℕ) (e : Expr) : 64 ≤ cost args e := by
  cases e <;> simp only [cost] <;> omega

theorem cost_positive (args : Fin 3 → ℕ) (e : Expr) : 0 < cost args e :=
  lt_of_lt_of_le (by norm_num) (cost_ge_sixty_four args e)

theorem safe_input (args : Fin 3 → ℕ) (i : Fin 3) : Safe args (.input i) := trivial
theorem safe_literal (args : Fin 3 → ℕ) (k : ℕ) : Safe args (.literal k) := trivial

end SchurFormal.NativeControl.Expr
