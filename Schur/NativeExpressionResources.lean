module
public import Schur.NativeFractionCertificates
public import Schur.ScheduleBaseGrowth
public section
namespace SchurFormal.NativeControl
open ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def SizeBound (e : Expr) : Prop :=
  ExponentialBound (fun n kd kp => (eval (inputData n kd kp) e : ℝ))
@[expose] noncomputable def CostBound (e : Expr) : Prop :=
  LinearBound (fun n kd kp => Expr.cost (inputData n kd kp) e)
@[expose] noncomputable def Resources (e : Expr) : Prop := SizeBound e ∧ CostBound e
@[expose] noncomputable def FractionResources (e : FractionExpr) : Prop :=
  Resources e.num ∧ Resources e.den

theorem linear_domination {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : LinearBound f)
    (hg : ∀ n kd kp, Valid n kd kp → g n kd kp ≤ f n kd kp) : LinearBound g := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C,fun n kd kp hv => (hg n kd kp hv).trans (hC n kd kp hv)⟩

theorem size_literal (c : ℕ) : SizeBound (.literal c) :=
  exponential_const c

theorem cost_literal (c : ℕ) : CostBound (.literal c) := linear_const 64

theorem resources_literal (c : ℕ) : Resources (.literal c) :=
  ⟨size_literal c,cost_literal c⟩

theorem resources_input (i : Fin 3) : Resources (.input i) := by
  refine ⟨?_,linear_const 64⟩
  fin_cases i
  · exact exponential_dimension
  · apply exponential_of_linear
    exact ⟨1,fun n kd kp _ => by simpa [one_mul,eval,inputData] using (exponent_le_inputScale n kd kp).1⟩
  · apply exponential_of_linear
    exact ⟨1,fun n kd kp _ => by simpa [one_mul,eval,inputData] using (exponent_le_inputScale n kd kp).2⟩

theorem resources_add {e g : Expr} (he : Resources e) (hg : Resources g) :
    Resources (.add e g) := by
  refine ⟨?_,linear_add (linear_add he.2 hg.2) (linear_const 64)⟩
  simpa only [SizeBound,eval,Nat.cast_add] using exponential_add he.1 hg.1

theorem resources_sub {e g : Expr} (he : Resources e) (hg : Resources g) :
    Resources (.sub e g) := by
  refine ⟨?_,linear_add (linear_add he.2 hg.2) (linear_const 64)⟩
  apply exponential_domination he.1
  intro n kd kp hv
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.sub_le (eval (inputData n kd kp) e) (eval (inputData n kd kp) g)

theorem resources_mul {e g : Expr} (he : Resources e) (hg : Resources g) :
    Resources (.mul e g) := by
  refine ⟨?_,linear_add (linear_add he.2 hg.2) (linear_const 64)⟩
  simpa only [SizeBound,eval,Nat.cast_mul] using exponential_mul he.1 hg.1

theorem resources_power {e : Expr} (he : Resources e) (k : ℕ) :
    Resources (.power k e) := by
  refine ⟨?_,linear_add (linear_add he.2 (linear_const k)) (linear_const 64)⟩
  simpa only [SizeBound,eval,Nat.cast_pow] using exponential_pow he.1 k

theorem resources_choose {p q yes no : Expr}
    (hp : Resources p) (hq : Resources q) (hy : Resources yes) (hn : Resources no) :
    Resources (.chooseLE p q yes no) := by
  refine ⟨?_,linear_add (linear_add (linear_add (linear_add hp.2 hq.2) hy.2) hn.2) (linear_const 64)⟩
  apply exponential_choice hy.1 hn.1
  intro n kd kp hv
  simp only [eval]
  split <;> simp_all

theorem resources_powerTwo {e : Expr} (he : Resources e)
    (hlin : LinearBound (fun n kd kp => eval (inputData n kd kp) e)) :
    Resources (.powerTwo e) := by
  constructor
  · obtain ⟨C,hC⟩ := hlin
    refine ⟨C,fun n kd kp hv => ?_⟩
    simp only [eval,Nat.cast_pow,Nat.cast_ofNat,abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
    exact pow_le_pow_right₀ (by norm_num) (hC n kd kp hv)
  · exact linear_add (linear_add he.2 (linear_add (linear_mul_const hlin 3) (linear_const 5))) (linear_const 64)

theorem log2_linear_of_size {e : Expr} (he : SizeBound e) :
    LinearBound (fun n kd kp => Nat.log2 (eval (inputData n kd kp) e)) := by
  obtain ⟨C,hC⟩ := he
  refine ⟨C,fun n kd kp hv => ?_⟩
  have h : eval (inputData n kd kp) e ≤ 2^(C*inputScale n kd kp) := by
    have hh := (le_abs_self _).trans (hC n kd kp hv)
    dsimp only at hh
    exact_mod_cast hh
  by_cases hz : eval (inputData n kd kp) e = 0
  · simp [hz]
  · have hpow : (2 : ℕ)^(C*inputScale n kd kp) < 2^(C*inputScale n kd kp+1) := by
      rw [pow_succ]
      have hp : 0 < (2 : ℕ)^(C*inputScale n kd kp) := by positivity
      omega
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).mpr (h.trans_lt hpow))

theorem resources_sqrt {e : Expr} (he : Resources e) :
    Resources (.ceilingSquareRoot e) := by
  constructor
  · apply exponential_domination (exponential_add he.1 (exponential_const 1))
    intro n kd kp hv
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]
    have hc : SelectorVM.ceilingSqrt (eval (inputData n kd kp) e) ≤ eval (inputData n kd kp) e + 1 := by
      apply (SelectorVM.ceilingSqrt_le_iff _ _).mpr
      nlinarith
    exact_mod_cast hc
  · exact linear_add (linear_add he.2
      (linear_add (linear_mul_const (log2_linear_of_size he.1) 8) (linear_const 16))) (linear_const 64)

theorem root_linear_of_size {u v : Expr} (k : ℕ) (hk : 0 < k)
    (hu : SizeBound u)
    (hpos : ∀ n kd kp, Valid n kd kp →
      0 < eval (inputData n kd kp) u ∧ 0 < eval (inputData n kd kp) v) :
    LinearBound (fun n kd kp =>
      SelectorVM.rationalRootExponent (eval (inputData n kd kp) u) (eval (inputData n kd kp) v) k) := by
  obtain ⟨C,hC⟩ := hu
  refine ⟨C,fun n kd kp hv => ?_⟩
  obtain ⟨hup,hvp⟩ := hpos n kd kp hv
  apply (SelectorVM.rationalRootExponent_le_iff _ _ _ _ hup hvp hk).mpr
  have huB : eval (inputData n kd kp) u ≤ 2^(C*inputScale n kd kp) := by
    have hh := (le_abs_self _).trans (hC n kd kp hv)
    dsimp only at hh
    exact_mod_cast hh
  have hkB : C*inputScale n kd kp ≤ k*(C*inputScale n kd kp) := Nat.le_mul_of_pos_left _ hk
  have hvB : 2^(k*(C*inputScale n kd kp)) ≤
      eval (inputData n kd kp) v * 2^(k*(C*inputScale n kd kp)) := Nat.le_mul_of_pos_left _ hvp
  exact huB.trans ((pow_le_pow_right₀ (by norm_num) hkB).trans hvB)

theorem resources_root {u v : Expr} (k : ℕ) (hu : Resources u) (hv : Resources v)
    (hs : ∀ n kd kp, Valid n kd kp → Expr.Safe (inputData n kd kp) (.rootExponent k u v)) :
    Resources (.rootExponent k u v) := by
  have hk : 0 < k := (hs 1 2 2 (by norm_num [Valid])).2.2.1
  have hl := root_linear_of_size k hk hu.1 (fun n kd kp h => ⟨(hs n kd kp h).2.2.2.1,(hs n kd kp h).2.2.2.2⟩)
  exact ⟨exponential_of_linear hl,
    linear_add (linear_add (linear_add hu.2 hv.2)
      (linear_add (linear_mul_const hl 4) (linear_const 6))) (linear_const 64)⟩

end SchurFormal.NativeControl
