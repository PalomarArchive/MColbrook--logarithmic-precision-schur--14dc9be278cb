module
public import Schur.NativeRatioCore
public import Schur.IntegerSelectors
public section
namespace SchurFormal.NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/- Integer syntax for parameter preparation. Roots and powers in this syntax
are mathematical specifications, to be compiled using the checked finite
selector, doubling and binary-search programs. They add no machine instruction. -/
inductive Expr where
  | input (i : Fin 3)
  | literal (k : ℕ)
  | add (p q : Expr)
  | sub (p q : Expr)
  | mul (p q : Expr)
  | power (k : ℕ) (p : Expr)
  | chooseLE (p q yes no : Expr)
  | powerTwo (p : Expr)
  | ceilingSquareRoot (p : Expr)
  | rootExponent (k : ℕ) (num den : Expr)

@[expose] noncomputable def eval (args : Fin 3 → ℕ) : Expr → ℕ
  | .input i => args i
  | .literal k => k
  | .add p q => eval args p + eval args q
  | .sub p q => eval args p - eval args q
  | .mul p q => eval args p * eval args q
  | .power k p => eval args p ^ k
  | .chooseLE p q yes no =>
      if eval args p ≤ eval args q then eval args yes else eval args no
  | .powerTwo p => 2 ^ eval args p
  | .ceilingSquareRoot p => SelectorVM.ceilingSqrt (eval args p)
  | .rootExponent k num den =>
      SelectorVM.rationalRootExponent (eval args num) (eval args den) k

@[expose] def inputData (n kd kp : ℕ) : Fin 3 → ℕ := ![n,kd,kp]

structure FractionExpr where
  num : Expr
  den : Expr

namespace FractionExpr

@[expose] noncomputable def evaluate (p : FractionExpr) (args : Fin 3 → ℕ) :
    NativeRatio.Ratio := ⟨eval args p.num,eval args p.den⟩

@[expose] def natural (p : Expr) : FractionExpr := ⟨p,.literal 1⟩
@[expose] def literal (k : ℕ) : FractionExpr := natural (.literal k)
@[expose] def add (p q : FractionExpr) : FractionExpr :=
  ⟨.add (.mul p.num q.den) (.mul q.num p.den),.mul p.den q.den⟩
@[expose] def mul (p q : FractionExpr) : FractionExpr :=
  ⟨.mul p.num q.num,.mul p.den q.den⟩
@[expose] def inv (p : FractionExpr) : FractionExpr := ⟨p.den,p.num⟩
@[expose] def div (p q : FractionExpr) : FractionExpr := mul p (inv q)
@[expose] def power (p : FractionExpr) (k : ℕ) : FractionExpr :=
  ⟨.power k p.num,.power k p.den⟩
@[expose] def minimum (p q : FractionExpr) : FractionExpr :=
  ⟨.chooseLE (.mul p.num q.den) (.mul q.num p.den) p.num q.num,
    .chooseLE (.mul p.num q.den) (.mul q.num p.den) p.den q.den⟩
@[expose] def maximum (p q : FractionExpr) : FractionExpr :=
  ⟨.chooseLE (.mul p.num q.den) (.mul q.num p.den) q.num p.num,
    .chooseLE (.mul p.num q.den) (.mul q.num p.den) q.den p.den⟩

@[expose] def rootExponent (p : FractionExpr) (k : ℕ) : Expr :=
  .rootExponent k p.num p.den
@[expose] def rootUp (p : FractionExpr) (k : ℕ) : FractionExpr :=
  natural (.powerTwo (rootExponent p k))
@[expose] def rootDown (p : FractionExpr) (k : ℕ) : FractionExpr :=
  inv (rootUp (inv p) k)
@[expose] def dyadic (p : Expr) : FractionExpr :=
  ⟨.literal 1,.powerTwo p⟩

theorem evaluate_natural (args : Fin 3 → ℕ) (p : Expr) :
    (natural p).evaluate args = NativeRatio.natural (eval args p) := rfl

theorem evaluate_literal (args : Fin 3 → ℕ) (k : ℕ) :
    (literal k).evaluate args = NativeRatio.natural k := rfl

theorem evaluate_add (args : Fin 3 → ℕ) (p q : FractionExpr) :
    (add p q).evaluate args = NativeRatio.add (p.evaluate args) (q.evaluate args) := rfl

theorem evaluate_mul (args : Fin 3 → ℕ) (p q : FractionExpr) :
    (mul p q).evaluate args = NativeRatio.mul (p.evaluate args) (q.evaluate args) := rfl

theorem evaluate_inv (args : Fin 3 → ℕ) (p : FractionExpr) :
    (inv p).evaluate args = NativeRatio.inv (p.evaluate args) := rfl

theorem evaluate_div (args : Fin 3 → ℕ) (p q : FractionExpr) :
    (div p q).evaluate args = NativeRatio.div (p.evaluate args) (q.evaluate args) := rfl

theorem evaluate_power (args : Fin 3 → ℕ) (p : FractionExpr) (k : ℕ) :
    (power p k).evaluate args = NativeRatio.power (p.evaluate args) k := rfl

theorem evaluate_minimum (args : Fin 3 → ℕ) (p q : FractionExpr) :
    (minimum p q).evaluate args = NativeRatio.minimum (p.evaluate args) (q.evaluate args) := by
  dsimp only [minimum,evaluate,eval,NativeRatio.minimum]
  split <;> rfl

theorem evaluate_maximum (args : Fin 3 → ℕ) (p q : FractionExpr) :
    (maximum p q).evaluate args = NativeRatio.maximum (p.evaluate args) (q.evaluate args) := by
  dsimp only [maximum,evaluate,eval,NativeRatio.maximum]
  split <;> rfl

theorem represents_dyadic (args : Fin 3 → ℕ) (p : Expr) :
    NativeRatio.Represents ((dyadic p).evaluate args) (dyadicValue (eval args p)) := by
  refine ⟨by dsimp [dyadic,evaluate,eval]; positivity,?_⟩
  simp only [NativeRatio.value,dyadic,evaluate,eval,dyadicValue,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_natCast,one_div]

theorem represents_rootUp (args : Fin 3 → ℕ) (p : FractionExpr) (k : ℕ)
    (x : ℝ) (hp : NativeRatio.Represents (p.evaluate args) x) :
    NativeRatio.Represents ((rootUp p k).evaluate args) (dyadicRootUp x k) := by
  constructor
  · change 0 < (1 : ℕ)
    decide
  · rw [← hp.2]
    simpa only [NativeRatio.value,rootUp,rootExponent,natural,evaluate,eval,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,div_one] using
        SelectorVM.rationalRootExponent_value (eval args p.num) (eval args p.den) k

theorem represents_rootDown (args : Fin 3 → ℕ) (p : FractionExpr) (k : ℕ)
    (x : ℝ) (hp : NativeRatio.Represents (p.evaluate args) x)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    NativeRatio.Represents ((rootDown p k).evaluate args) (dyadicRootDown x k) := by
  have hinv : NativeRatio.Represents ((inv p).evaluate args) x⁻¹ :=
    NativeRatio.represents_inv hp hx
  have hu := represents_rootUp args (inv p) k x⁻¹ hinv
  have hh := NativeRatio.represents_inv hu (dyadicRootUp_pos x⁻¹ k)
  rw [SelectorVM.dyadicRootDown_inverse_up x hx hx1 k]
  exact hh

end FractionExpr
end SchurFormal.NativeControl
