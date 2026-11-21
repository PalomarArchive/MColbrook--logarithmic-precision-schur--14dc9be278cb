module

public import Schur.ExplicitParameters
public import Schur.SqrtUpperSchedule

public section
namespace SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def requestParameters (n kd kp : ℕ) : Parameters :=
  parameters n (dyadicValue kd) (dyadicValue kp) (sqrtUpper64 n)

@[expose] noncomputable def requestedPrecision (n kd kp : ℕ) : ℕ :=
  PrecisionSchedule.directBits (requestParameters n kd kp).toData

theorem requestParameters_domain (n : ℕ) (hn : 0 < n) (delta p : ℝ) (kd kp : ℕ)
    (hdelta : delta < 1 / 2) (hp : p < 1 / 2)
    (hkd : RequestEncoding delta kd) (hkp : RequestEncoding p kp) :
    PrecisionSchedule.Domain (requestParameters n kd kp).toData := by
  exact parameters_domain n hn _ _ _
    (by unfold dyadicValue; positivity) (hkd.2.trans_lt hdelta)
    (by unfold dyadicValue; positivity) (hkp.2.trans_lt hp)
    (sqrtUpper64_positive n hn)

theorem requestedPrecision_ge_two (n kd kp : ℕ) : 2 ≤ requestedPrecision n kd kp := by
  have h := PrecisionSchedule.directPrecision_representation
    (requestParameters n kd kp).toData (requestedPrecision n kd kp) le_rfl
  exact h.1

theorem requestedPrecision_all_bounds (n : ℕ) (hn : 0 < n) (delta p : ℝ) (kd kp : ℕ)
    (hdelta : delta < 1 / 2) (hp : p < 1 / 2)
    (hkd : RequestEncoding delta kd) (hkp : RequestEncoding p kp)
    (b : ℕ) (hb : requestedPrecision n kd kp ≤ b) :
    let q := (requestParameters n kd kp).toData
    (∀ i : Fin 10, (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * (2 : ℝ) ^ (-(b : ℤ)) ≤
      PrecisionSchedule.accuracyRow q i) ∧
    ((2 : ℝ) ^ (-(b : ℤ)) ≤ q.zeta * dyadicValue q.ell /
      ((2 : ℝ) ^ 60 * ((q.ell : ℝ) + 1) ^ 2 * ((q.J : ℝ) + 1) ^ 2)) ∧
    (2 ≤ b ∧ q.mU + 2 ≤ b ∧
      2 * Nat.ceil (Real.log (2 * (q.J : ℝ) + 2) / Real.log 2) + 2 ≤ b ∧
      q.H + q.mG + 4 ≤ b) := by
  let q := (requestParameters n kd kp).toData
  have hq : PrecisionSchedule.Domain q :=
    requestParameters_domain n hn delta p kd kp hdelta hp hkd hkp
  exact ⟨(fun i => PrecisionSchedule.directPrecision_rows q hq b hb i),
    PrecisionSchedule.directPrecision_sampler q hq b hb,
    PrecisionSchedule.directPrecision_representation q b hb⟩

end SchurFormal.ExplicitSchedule
