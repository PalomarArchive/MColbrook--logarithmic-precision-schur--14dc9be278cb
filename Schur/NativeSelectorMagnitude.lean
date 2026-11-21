module
public import Schur.NativeSelectorBounds

public section
namespace SchurFormal.SelectorVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem index_le_power (base e : ℕ) (hbase : 2 ≤ base) : e+1 ≤ base^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hp : 0 < base^e := pow_pos (by omega) e
    rw [pow_succ]
    nlinarith

theorem rationalRoot_power_bound (u v k : ℕ) (hu : 0<u) (hv : 0<v) (hk : 0<k) :
    (2^k)^(rationalRootExponent u v k) ≤ 2^k*u := by
  let e := rationalRootExponent u v k
  have hb : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
  by_cases he : e=0
  · simp only [e,he,pow_zero]
    nlinarith
  · have hbefore := rationalRootExponent_before u v k hu hv hk (e-1) (by omega)
    have hlow : (2^k)^(e-1) ≤ u := by
      have hv1 : 1 ≤ v := hv
      nlinarith
    calc
      (2^k)^e = (2^k)^(e-1)*2^k := by
        nth_rw 1 [show e=(e-1)+1 by omega]
        rw [pow_succ]
      _ ≤ u*2^k := Nat.mul_le_mul_right _ hlow
      _ = 2^k*u := Nat.mul_comm _ _

theorem rationalRoot_entry_prefix_nat_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (u v k M t : ℕ)
    (hu0 : 0<u) (hv0 : 0<v) (hk : 0<k)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hu : s.naturals 0=u) (hv : s.naturals 3=v) (hb : s.naturals 4=2^k)
    (hM : ∀ r,s.naturals r≤M) (hbig : 2^k*u*(v+1)≤M)
    (ht : t≤4*rationalRootExponent u v k+5) :
    ∀ r,(runFrom selectorProgram A tape s t).naturals r≤M := by
  have hbase : 2≤2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
  have hp := rationalRoot_power_bound u v k hu0 hv0 hk
  have hpower : (2^k)^(rationalRootExponent u v k) ≤ M := by nlinarith
  have hindex : rationalRootExponent u v k+1 ≤ M :=
    (index_le_power _ _ hbase).trans hpower
  have hvp : v*(2^k)^(rationalRootExponent u v k) ≤ M := by nlinarith
  exact selector_entry_prefix_nat_bound A tape s u v (2^k) _ M t hpc hs hu hv hb
    hM (by omega) hindex hpower hvp
    (rationalRootExponent_before u v k hu0 hv0 hk) ht

#print axioms index_le_power
#print axioms rationalRoot_power_bound
#print axioms rationalRoot_entry_prefix_nat_bound
end SchurFormal.SelectorVM
