module
public import Schur.NativeExpressionResources
public section
namespace SchurFormal.NativeControl.Expr
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def child (e : Expr) (i : Fin 4) : Option Expr :=
  match e,i.val with
  | .add p _,0 | .sub p _,0 | .mul p _,0 => some p
  | .add _ q,1 | .sub _ q,1 | .mul _ q,1 => some q
  | .power _ p,0 | .powerTwo p,0 | .ceilingSquareRoot p,0 => some p
  | .chooseLE p _ _ _,0 => some p
  | .chooseLE _ q _ _,1 => some q
  | .chooseLE _ _ yes _,2 => some yes
  | .chooseLE _ _ _ no,3 => some no
  | .rootExponent _ num _,0 => some num
  | .rootExponent _ _ den,1 => some den
  | _,_ => none

theorem child_cost_le (args : Fin 3→ℕ) (e c : Expr) (i : Fin 4)
    (hc : child e i = some c) : cost args c ≤ cost args e := by
  cases e <;> fin_cases i <;> simp [child] at hc
  all_goals subst c
  all_goals simp only [cost]
  all_goals omega

@[expose] def follow (e : Expr) : List (Fin 4) → Option Expr
  | [] => some e
  | i::path => (child e i).bind (fun c=>follow c path)

theorem follow_cost_le (args : Fin 3→ℕ) (e c : Expr) (path : List (Fin 4))
    (hc : follow e path = some c) : cost args c ≤ cost args e := by
  induction path generalizing e with
  | nil =>
      simp only [follow,Option.some.injEq] at hc
      subst c
      exact le_rfl
  | cons i path ih =>
      cases hd : child e i with
      | none => simp [follow,hd] at hc
      | some d =>
          have htail : follow d path = some c := by simpa [follow,hd] using hc
          exact (ih d htail).trans (child_cost_le args e d i hd)

theorem costBound_follow {e c : Expr} (he : CostBound e) (path : List (Fin 4))
    (hc : follow e path = some c) : CostBound c := by
  apply linear_domination he
  intro n kd kp hv
  exact follow_cost_le (inputData n kd kp) e c path hc

@[expose] noncomputable def localCost (args : Fin 3→ℕ) : Expr→ℕ
  | .input _ | .literal _ => 64
  | .add _ _ | .sub _ _ | .mul _ _ => 192
  | .power k _ => 64+k+64
  | .chooseLE _ _ _ _ => 320
  | .powerTwo p => 64+(3*eval args p+5)+64
  | .ceilingSquareRoot p => 64+(8*Nat.log2 (eval args p)+16)+64
  | .rootExponent k num den =>
      64+64+(4*SelectorVM.rationalRootExponent (eval args num) (eval args den) k+6)+64

theorem localCost_le_cost (args : Fin 3→ℕ) (e : Expr) :
    localCost args e ≤ cost args e := by
  cases e with
  | input i => exact le_rfl
  | literal k => exact le_rfl
  | add p q | sub p q | mul p q =>
      have hp:=cost_ge_sixty_four args p
      have hq:=cost_ge_sixty_four args q
      dsimp only [localCost,cost]
      omega
  | power k p =>
      have hp:=cost_ge_sixty_four args p
      dsimp only [localCost,cost]
      omega
  | chooseLE p q yes no =>
      have hp:=cost_ge_sixty_four args p
      have hq:=cost_ge_sixty_four args q
      have hy:=cost_ge_sixty_four args yes
      have hn:=cost_ge_sixty_four args no
      dsimp only [localCost,cost]
      omega
  | powerTwo p | ceilingSquareRoot p =>
      have hp:=cost_ge_sixty_four args p
      dsimp only [localCost,cost]
      omega
  | rootExponent k num den =>
      have hn:=cost_ge_sixty_four args num
      have hd:=cost_ge_sixty_four args den
      dsimp only [localCost,cost]
      omega

end SchurFormal.NativeControl.Expr
