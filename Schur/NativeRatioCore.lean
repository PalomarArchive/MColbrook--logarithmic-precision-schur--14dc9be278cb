module
public import Schur.ControlEnvelope
public section
namespace SchurFormal.NativeRatio
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure Ratio where
  num : ℕ
  den : ℕ
  deriving DecidableEq

@[expose] noncomputable def value (q : Ratio) : ℝ := (q.num : ℝ)/q.den
@[expose] noncomputable def Represents (q : Ratio) (x : ℝ) : Prop :=
  0 < q.den ∧ value q = x

@[expose] def natural (k : ℕ) : Ratio := ⟨k,1⟩
@[expose] def add (p q : Ratio) : Ratio :=
  ⟨p.num*q.den+q.num*p.den,p.den*q.den⟩
@[expose] def mul (p q : Ratio) : Ratio :=
  ⟨p.num*q.num,p.den*q.den⟩
@[expose] def inv (q : Ratio) : Ratio := ⟨q.den,q.num⟩
@[expose] def div (p q : Ratio) : Ratio := mul p (inv q)
@[expose] def power (q : Ratio) (k : ℕ) : Ratio := ⟨q.num^k,q.den^k⟩
@[expose] def minimum (p q : Ratio) : Ratio :=
  if p.num*q.den ≤ q.num*p.den then p else q
@[expose] def maximum (p q : Ratio) : Ratio :=
  if p.num*q.den ≤ q.num*p.den then q else p

theorem represents_natural (k : ℕ) : Represents (natural k) (k : ℝ) := by
  constructor <;> simp [natural,value]

theorem numerator_positive {q : Ratio} {x : ℝ}
    (hq : Represents q x) (hx : 0 < x) : 0 < q.num := by
  by_contra h
  have hz : q.num = 0 := by omega
  have hv : x = 0 := by
    rw [← hq.2]
    simp [value,hz]
  linarith

theorem represents_add {p q : Ratio} {x y : ℝ}
    (hp : Represents p x) (hq : Represents q y) :
    Represents (add p q) (x+y) := by
  refine ⟨Nat.mul_pos hp.1 hq.1,?_⟩
  rw [← hp.2,← hq.2]
  dsimp only [value,add]
  push_cast
  field_simp [ne_of_gt (Nat.cast_pos.mpr hp.1 : (0 : ℝ) < p.den),
    ne_of_gt (Nat.cast_pos.mpr hq.1 : (0 : ℝ) < q.den)] <;> ring

theorem represents_mul {p q : Ratio} {x y : ℝ}
    (hp : Represents p x) (hq : Represents q y) :
    Represents (mul p q) (x*y) := by
  refine ⟨Nat.mul_pos hp.1 hq.1,?_⟩
  rw [← hp.2,← hq.2]
  simp only [value,mul,Nat.cast_mul,mul_div_mul_comm]

theorem represents_inv {q : Ratio} {x : ℝ}
    (hq : Represents q x) (hx : 0 < x) :
    Represents (inv q) x⁻¹ := by
  refine ⟨numerator_positive hq hx,?_⟩
  rw [← hq.2]
  simp only [value,inv,inv_div]

theorem represents_div {p q : Ratio} {x y : ℝ}
    (hp : Represents p x) (hq : Represents q y) (hy : 0 < y) :
    Represents (div p q) (x/y) := by
  simpa only [div,div_eq_mul_inv] using represents_mul hp (represents_inv hq hy)

theorem represents_power {q : Ratio} {x : ℝ}
    (hq : Represents q x) (k : ℕ) : Represents (power q k) (x^k) := by
  refine ⟨pow_pos hq.1 k,?_⟩
  rw [← hq.2]
  simp only [value,power,Nat.cast_pow,div_pow]

theorem comparison_correct {p q : Ratio} {x y : ℝ}
    (hp : Represents p x) (hq : Represents q y) :
    p.num*q.den ≤ q.num*p.den ↔ x ≤ y := by
  rw [← hp.2,← hq.2,value,value,
    div_le_div_iff₀ (Nat.cast_pos.mpr hp.1) (Nat.cast_pos.mpr hq.1)]
  exact_mod_cast Iff.rfl

theorem represents_minimum {p q : Ratio} {x y : ℝ}
    (hp : Represents p x) (hq : Represents q y) :
    Represents (minimum p q) (min x y) := by
  by_cases h : p.num*q.den ≤ q.num*p.den
  · rw [minimum,if_pos h,min_eq_left ((comparison_correct hp hq).mp h)]
    exact hp
  · have hyx : y ≤ x := le_of_not_ge (fun hh => h ((comparison_correct hp hq).mpr hh))
    rw [minimum,if_neg h,min_eq_right hyx]
    exact hq

theorem represents_maximum {p q : Ratio} {x y : ℝ}
    (hp : Represents p x) (hq : Represents q y) :
    Represents (maximum p q) (max x y) := by
  by_cases h : p.num*q.den ≤ q.num*p.den
  · rw [maximum,if_pos h,max_eq_right ((comparison_correct hp hq).mp h)]
    exact hq
  · have hyx : y ≤ x := le_of_not_ge (fun hh => h ((comparison_correct hp hq).mpr hh))
    rw [maximum,if_neg h,max_eq_left hyx]
    exact hp

end SchurFormal.NativeRatio
