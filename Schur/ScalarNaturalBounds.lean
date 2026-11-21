module
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] def NoNaturalArithmetic (P : Program) : Prop :=
  ∀pc,match P.code pc with
    | .naturalArithmetic _ _ _ _ _=>False
    | _=>True

theorem transition_naturals_without_arithmetic {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (M : ℕ)
    (hNo:NoNaturalArithmetic P) (hLiteral:NativeLiteralBound P M)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(transition P A tape s).naturals r≤M := by
  intro r
  by_cases hw:writesNatural (P.code s.pc) r
  · cases hc:P.code s.pc <;> simp only [hc,writesNatural] at hw
    case natural dst k next=>
      subst r
      cases hs:s.status with
      | running=>simpa [transition,hs,hc] using hLiteral s.pc dst k next hc
      | fault=>simpa [transition,hs,hc] using hNat dst
      | halted base=>simpa [transition,hs,hc] using hNat dst
    case naturalArithmetic op dst x y next=>
      have hFalse:=hNo s.pc
      simp only [hc] at hFalse
  · rw [transition_natural_frame A tape s r hw]
    exact hNat r

theorem runFrom_naturals_without_arithmetic {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (M : ℕ)
    (hNo:NoNaturalArithmetic P) (hLiteral:NativeLiteralBound P M)
    (hNat:∀r,s.naturals r≤M) :
    ∀t,∀r,(runFrom P A tape s t).naturals r≤M := by
  intro t
  induction t with
  | zero=>exact hNat
  | succ t ih=>
    exact transition_naturals_without_arithmetic A tape
      (runFrom P A tape s t) M hNo hLiteral ih

end SchurFormal.Operational

