module
public import Schur.NativeExpressionResources
public section
namespace SchurFormal.NativeControl
open ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem count_linear {e : Expr} {f : ℕ → ℕ → ℕ → ℕ}
    (he : CountRealises e f) (hf : LinearBound f) :
    LinearBound (fun n kd kp => eval (inputData n kd kp) e) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,?_⟩
  intro n kd kp hv
  dsimp only
  rw [(he n kd kp hv).1]
  exact hC n kd kp hv

theorem fraction_resources_natural {e : Expr} (he : Resources e) :
    FractionResources (FractionExpr.natural e) := ⟨he,resources_literal 1⟩

theorem fraction_resources_literal (c : ℕ) : FractionResources (FractionExpr.literal c) :=
  fraction_resources_natural (resources_literal c)

theorem fraction_resources_add {e f : FractionExpr}
    (he : FractionResources e) (hf : FractionResources f) :
    FractionResources (FractionExpr.add e f) :=
  ⟨resources_add (resources_mul he.1 hf.2) (resources_mul hf.1 he.2),
    resources_mul he.2 hf.2⟩

theorem fraction_resources_mul {e f : FractionExpr}
    (he : FractionResources e) (hf : FractionResources f) :
    FractionResources (FractionExpr.mul e f) :=
  ⟨resources_mul he.1 hf.1,resources_mul he.2 hf.2⟩

theorem fraction_resources_inv {e : FractionExpr} (he : FractionResources e) :
    FractionResources (FractionExpr.inv e) := ⟨he.2,he.1⟩

theorem fraction_resources_div {e f : FractionExpr}
    (he : FractionResources e) (hf : FractionResources f) :
    FractionResources (FractionExpr.div e f) :=
  fraction_resources_mul he (fraction_resources_inv hf)

theorem fraction_resources_power {e : FractionExpr} (he : FractionResources e) (k : ℕ) :
    FractionResources (FractionExpr.power e k) :=
  ⟨resources_power he.1 k,resources_power he.2 k⟩

theorem fraction_resources_min {e f : FractionExpr}
    (he : FractionResources e) (hf : FractionResources f) :
    FractionResources (FractionExpr.minimum e f) :=
  ⟨resources_choose (resources_mul he.1 hf.2) (resources_mul hf.1 he.2) he.1 hf.1,
    resources_choose (resources_mul he.1 hf.2) (resources_mul hf.1 he.2) he.2 hf.2⟩

theorem fraction_resources_max {e f : FractionExpr}
    (he : FractionResources e) (hf : FractionResources f) :
    FractionResources (FractionExpr.maximum e f) :=
  ⟨resources_choose (resources_mul he.1 hf.2) (resources_mul hf.1 he.2) hf.1 he.1,
    resources_choose (resources_mul he.1 hf.2) (resources_mul hf.1 he.2) hf.2 he.2⟩

theorem fraction_resources_dyadic {e : Expr} (he : Resources e)
    (hl : LinearBound (fun n kd kp => eval (inputData n kd kp) e)) :
    FractionResources (FractionExpr.dyadic e) :=
  ⟨resources_literal 1,resources_powerTwo he hl⟩

theorem root_count_resources {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : FractionResources e) (hr : Realises e f) (k : ℕ) (hk : 0 < k)
    (hp : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    Resources (FractionExpr.rootExponent e k) := by
  apply resources_root k he.1 he.2
  intro n kd kp hv
  obtain ⟨hvx,hsn,hsd⟩ := hr n kd kp hv
  exact ⟨hsn,hsd,hk,NativeRatio.numerator_positive hvx (hp n kd kp hv),hvx.1⟩

theorem root_count_linear {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : FractionResources e) (hr : Realises e f) (k : ℕ) (hk : 0 < k)
    (hp : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    LinearBound (fun n kd kp => eval (inputData n kd kp) (FractionExpr.rootExponent e k)) := by
  apply root_linear_of_size k hk he.1.1
  intro n kd kp hv
  have hh := (hr n kd kp hv).1
  exact ⟨NativeRatio.numerator_positive hh (hp n kd kp hv),hh.1⟩

theorem fraction_resources_rootUp {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : FractionResources e) (hr : Realises e f) (k : ℕ) (hk : 0 < k)
    (hp : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    FractionResources (FractionExpr.rootUp e k) :=
  fraction_resources_natural (resources_powerTwo
    (root_count_resources he hr k hk hp) (root_count_linear he hr k hk hp))

theorem fraction_resources_rootDown {e : FractionExpr} {f : ℕ → ℕ → ℕ → ℝ}
    (he : FractionResources e) (hr : Realises e f) (k : ℕ) (hk : 0 < k)
    (hp : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    FractionResources (FractionExpr.rootDown e k) := by
  apply fraction_resources_inv
  apply fraction_resources_rootUp (fraction_resources_inv he) (realises_inv hr hp) k hk
  intro n kd kp hv
  exact inv_pos.mpr (hp n kd kp hv)


theorem root_value_linear_of_safe {u v : Expr} (k : ℕ) (hu : Resources u)
    (hs : ∀ n kd kp, Valid n kd kp → Expr.Safe (inputData n kd kp) (.rootExponent k u v)) :
    LinearBound (fun n kd kp => eval (inputData n kd kp) (.rootExponent k u v)) := by
  have hk : 0 < k := (hs 1 2 2 (by norm_num [Valid])).2.2.1
  exact root_linear_of_size k hk hu.1
    (fun n kd kp h => ⟨(hs n kd kp h).2.2.2.1,(hs n kd kp h).2.2.2.2⟩)

theorem root_resources_of_count {u v : Expr} {f : ℕ → ℕ → ℕ → ℕ}
    (k : ℕ) (hu : Resources u) (hv : Resources v)
    (hc : CountRealises (.rootExponent k u v) f) :
    Resources (.rootExponent k u v) :=
  resources_root k hu hv (fun n kd kp h => (hc n kd kp h).2)

theorem fraction_resources_rootUp_safe {e : FractionExpr} (k : ℕ)
    (he : FractionResources e)
    (hs : ∀ n kd kp, Valid n kd kp →
      Expr.Safe (inputData n kd kp) (FractionExpr.rootUp e k).num) :
    FractionResources (FractionExpr.rootUp e k) :=
  fraction_resources_natural (resources_powerTwo
    (resources_root k he.1 he.2 hs) (root_value_linear_of_safe k he.1 hs))

theorem fraction_resources_rootDown_safe {e : FractionExpr} (k : ℕ)
    (he : FractionResources e)
    (hs : ∀ n kd kp, Valid n kd kp →
      Expr.Safe (inputData n kd kp) (FractionExpr.rootDown e k).den) :
    FractionResources (FractionExpr.rootDown e k) :=
  fraction_resources_inv (fraction_resources_rootUp_safe k (fraction_resources_inv he) hs)

end SchurFormal.NativeControl
