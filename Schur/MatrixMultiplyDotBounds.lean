module
public import Schur.MatrixMultiplyStorage
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.MultiplyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem multiply_literal_bound (M : ℕ) (hM:2≤M) : NativeLiteralBound multiplyProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [multiplyProgram] at hc <;> cases hc <;> omega

theorem innerAfter_sharp_naturals (s : MachineState multiplyProgram)
    (b n a c i j k M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hn:n≤M) (hk:k<n) (hj:j<n)
    (hend:c+2*n*n≤M) :
    ∀r,(innerAfter s b n a c i j k).naturals r≤M := by
  have haddr:address c n k j+1≤M:=(address_bounds (base:=c) hk hj).2.le.trans hend
  have hflat:n*k+j≤M:=by dsimp [address] at haddr;omega
  intro r
  simp only [innerAfter,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem dotAfter_sharp_naturals (s : MachineState multiplyProgram)
    (b n a c i j k M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hn:n≤M) (hk:k≤n) (hj:j<n)
    (hend:c+2*n*n≤M) :
    ∀r,(dotAfter b n a c i j s k).naturals r≤M := by
  induction k generalizing s with
  | zero=>exact hNat
  | succ k ih=>
    exact ih (innerAfter s b n a c i j k)
      (innerAfter_sharp_naturals s b n a c i j k M hNat hn (by omega) hj hend) (by omega)

theorem dot_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c i j k M : ℕ)
    (h:DotReady s b n a c i j k) (hM:2≤M)
    (hNat:∀r,s.naturals r≤M) (hn:n≤M) (hk:k≤n) (hj:j<n)
    (hend:c+2*n*n≤M) :
    ∀t,t≤24*k → ∀r,(runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  induction k generalizing s with
  | zero=>
    intro t ht r
    have ht0:t=0:=by omega
    rw [ht0]
    exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ k ih=>
    intro t ht r
    by_cases hshort:t≤24
    · exact runFrom_prefix_naturals_bound A tape s M 24 hM
        (multiply_literal_bound M hM) hNat t hshort r
    · have hNext:=innerAfter_sharp_naturals s b n a c i j k M hNat hn (by omega) hj hend
      have hRec:=ih (innerAfter s b n a c i j k)
        (innerAfter_ready s b n a c i j k h) hNext (by omega) (t-24) (by omega) r
      have hRun:runFrom multiplyProgram A tape s t=
          runFrom multiplyProgram A tape (innerAfter s b n a c i j k) (t-24):=by
        calc
          _=runFrom multiplyProgram A tape s (24+(t-24)):=by congr 1;omega
          _=_:=by rw [runFrom_add,inner_iteration A tape s b n a c i j k h]
      rw [hRun]
      exact hRec

end SchurFormal.MultiplyVM

