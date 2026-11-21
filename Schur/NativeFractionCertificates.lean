module
public import Schur.NativeExpressionSpecification
public import Schur.ScheduleBaseGrowth
public section
namespace SchurFormal.NativeControl
open ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def CountRealises (e : Expr)
    (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n kd kp, Valid n kd kp →
    eval (inputData n kd kp) e = f n kd kp ∧ Expr.Safe (inputData n kd kp) e

@[expose] noncomputable def Realises (e : FractionExpr)
    (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n kd kp, Valid n kd kp →
    NativeRatio.Represents (e.evaluate (inputData n kd kp)) (f n kd kp) ∧
      Expr.Safe (inputData n kd kp) e.num ∧ Expr.Safe (inputData n kd kp) e.den

theorem count_input (i : Fin 3) :
    CountRealises (.input i) (fun n kd kp => inputData n kd kp i) :=
  fun _ _ _ _ => ⟨rfl,trivial⟩

theorem count_literal (c : ℕ) : CountRealises (.literal c) (fun _ _ _ => c) :=
  fun _ _ _ _ => ⟨rfl,trivial⟩

theorem count_add {e g : Expr} {f h : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f) (hg : CountRealises g h) :
    CountRealises (.add e g) (fun n kd kp => f n kd kp + h n kd kp) := by
  intro n kd kp hv
  obtain ⟨hev,hes⟩ := he n kd kp hv
  obtain ⟨hgv,hgs⟩ := hg n kd kp hv
  exact ⟨by simp only [eval,hev,hgv],hes,hgs⟩

theorem count_mul {e g : Expr} {f h : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f) (hg : CountRealises g h) :
    CountRealises (.mul e g) (fun n kd kp => f n kd kp * h n kd kp) := by
  intro n kd kp hv
  obtain ⟨hev,hes⟩ := he n kd kp hv
  obtain ⟨hgv,hgs⟩ := hg n kd kp hv
  exact ⟨by simp only [eval,hev,hgv],hes,hgs⟩

theorem count_max {e g : Expr} {f h : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f) (hg : CountRealises g h) :
    CountRealises (.chooseLE e g g e) (fun n kd kp => max (f n kd kp) (h n kd kp)) := by
  intro n kd kp hv
  obtain ⟨hev,hes⟩ := he n kd kp hv
  obtain ⟨hgv,hgs⟩ := hg n kd kp hv
  refine ⟨?_,hes,hgs,hgs,hes⟩
  simp only [eval,hev,hgv]
  split_ifs with hc
  · exact (max_eq_right hc).symm
  · exact (max_eq_left (le_of_not_ge hc)).symm

theorem count_sqrt {e : Expr} {f : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    CountRealises (.ceilingSquareRoot e)
      (fun n kd kp => SelectorVM.ceilingSqrt (f n kd kp)) := by
  intro n kd kp hv
  obtain ⟨hev,hes⟩ := he n kd kp hv
  exact ⟨by simp only [eval,hev],hes,by rw [hev]; exact hpos n kd kp hv⟩

theorem realises_natural {e : Expr} {f : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f) :
    Realises (FractionExpr.natural e) (fun n kd kp => (f n kd kp : ℝ)) := by
  intro n kd kp hv
  obtain ⟨hev,hes⟩ := he n kd kp hv
  refine ⟨?_,hes,trivial⟩
  rw [FractionExpr.evaluate_natural,hev]
  exact NativeRatio.represents_natural _

theorem realises_literal (c : ℕ) :
    Realises (FractionExpr.literal c) (fun _ _ _ => (c : ℝ)) :=
  realises_natural (count_literal c)

theorem realises_add {e g : FractionExpr} {f h : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (hg : Realises g h) :
    Realises (FractionExpr.add e g) (fun n kd kp => f n kd kp + h n kd kp) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  obtain ⟨hgv,hgn,hgd⟩ := hg n kd kp hv
  exact ⟨by rw [FractionExpr.evaluate_add]; exact NativeRatio.represents_add hev hgv,
    ⟨⟨hen,hgd⟩,hgn,hed⟩,hed,hgd⟩

theorem realises_mul {e g : FractionExpr} {f h : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (hg : Realises g h) :
    Realises (FractionExpr.mul e g) (fun n kd kp => f n kd kp * h n kd kp) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  obtain ⟨hgv,hgn,hgd⟩ := hg n kd kp hv
  exact ⟨by rw [FractionExpr.evaluate_mul]; exact NativeRatio.represents_mul hev hgv,
    ⟨hen,hgn⟩,hed,hgd⟩

theorem realises_inv {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    Realises (FractionExpr.inv e) (fun n kd kp => (f n kd kp)⁻¹) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  exact ⟨by rw [FractionExpr.evaluate_inv]; exact NativeRatio.represents_inv hev (hpos n kd kp hv),
    hed,hen⟩

theorem realises_div {e g : FractionExpr} {f h : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (hg : Realises g h)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < h n kd kp) :
    Realises (FractionExpr.div e g) (fun n kd kp => f n kd kp / h n kd kp) := by
  simpa only [FractionExpr.div,div_eq_mul_inv] using
    realises_mul he (realises_inv hg hpos)

theorem realises_power {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (k : ℕ) :
    Realises (FractionExpr.power e k) (fun n kd kp => f n kd kp ^ k) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  exact ⟨by rw [FractionExpr.evaluate_power]; exact NativeRatio.represents_power hev k,hen,hed⟩

theorem realises_min {e g : FractionExpr} {f h : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (hg : Realises g h) :
    Realises (FractionExpr.minimum e g) (fun n kd kp => min (f n kd kp) (h n kd kp)) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  obtain ⟨hgv,hgn,hgd⟩ := hg n kd kp hv
  exact ⟨by rw [FractionExpr.evaluate_minimum]; exact NativeRatio.represents_minimum hev hgv,
    ⟨⟨hen,hgd⟩,⟨hgn,hed⟩,hen,hgn⟩,⟨⟨hen,hgd⟩,⟨hgn,hed⟩,hed,hgd⟩⟩

theorem realises_max {e g : FractionExpr} {f h : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (hg : Realises g h) :
    Realises (FractionExpr.maximum e g) (fun n kd kp => max (f n kd kp) (h n kd kp)) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  obtain ⟨hgv,hgn,hgd⟩ := hg n kd kp hv
  exact ⟨by rw [FractionExpr.evaluate_maximum]; exact NativeRatio.represents_maximum hev hgv,
    ⟨⟨hen,hgd⟩,⟨hgn,hed⟩,hgn,hen⟩,⟨⟨hen,hgd⟩,⟨hgn,hed⟩,hgd,hed⟩⟩

theorem count_root {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (k : ℕ) (hk : 0 < k)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    CountRealises (FractionExpr.rootExponent e k)
      (fun n kd kp => Nat.ceil (Real.logb 2 (f n kd kp) / (k : ℝ))) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  refine ⟨?_,hen,hed,hk,NativeRatio.numerator_positive hev (hpos n kd kp hv),hev.1⟩
  change SelectorVM.rationalRootExponent _ _ _ = _
  rw [SelectorVM.rationalRootExponent]
  congr 2
  exact congrArg (Real.logb 2) hev.2

theorem count_log {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    CountRealises (FractionExpr.rootExponent e 1)
      (fun n kd kp => Nat.ceil (Real.log (f n kd kp) / Real.log 2)) := by
  simpa only [Nat.cast_one,div_one,Real.logb] using count_root he 1 (by norm_num) hpos

theorem realises_dyadic {e : Expr} {f : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f) :
    Realises (FractionExpr.dyadic e) (fun n kd kp => dyadicValue (f n kd kp)) := by
  intro n kd kp hv
  obtain ⟨hev,hes⟩ := he n kd kp hv
  exact ⟨by simpa only [hev] using FractionExpr.represents_dyadic (inputData n kd kp) e,trivial,hes⟩

theorem realises_rootUp {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (k : ℕ) (hk : 0 < k)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    Realises (FractionExpr.rootUp e k) (fun n kd kp => dyadicRootUp (f n kd kp) k) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  exact ⟨FractionExpr.represents_rootUp _ e k _ hev,
    ⟨hen,hed,hk,NativeRatio.numerator_positive hev (hpos n kd kp hv),hev.1⟩,trivial⟩

theorem realises_rootDown {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : Realises e f) (k : ℕ) (hk : 0 < k)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp)
    (hsmall : ∀ n kd kp, Valid n kd kp → f n kd kp ≤ 1) :
    Realises (FractionExpr.rootDown e k) (fun n kd kp => dyadicRootDown (f n kd kp) k) := by
  intro n kd kp hv
  obtain ⟨hev,hen,hed⟩ := he n kd kp hv
  refine ⟨FractionExpr.represents_rootDown _ e k _ hev
      (hpos n kd kp hv) (hsmall n kd kp hv),trivial,?_⟩
  exact ⟨hed,hen,hk,hev.1,NativeRatio.numerator_positive hev (hpos n kd kp hv)⟩

end SchurFormal.NativeControl
