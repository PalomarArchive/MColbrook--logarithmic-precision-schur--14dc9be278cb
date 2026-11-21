module
public import Schur.MagnitudeSchedule
public import Schur.StoredSign
public section
namespace SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem magnitudeExponent_pos (q : Parameters) : 0<magnitudeExponent q := by
  have h:=magnitudeR_ge_two q
  by_contra hn
  have hz:magnitudeExponent q=0:=by omega
  norm_num [magnitudeR,hz] at h

@[expose] noncomputable def magnitudeThresholdExponent (q : Parameters) : ℕ :=
  100*magnitudeExponent q-2

theorem magnitudeThreshold_power (q : Parameters) :
    magnitudeR q^100/4=(2:ℝ)^(magnitudeThresholdExponent q) := by
  have he:=magnitudeExponent_pos q
  have hnat:2≤100*magnitudeExponent q:=by omega
  have hp:magnitudeR q^100=(2:ℝ)^((100*magnitudeExponent q:ℕ):ℤ):=by
    rw [zpow_natCast,magnitudeR,←pow_mul,Nat.mul_comm]
  have hden:(4:ℝ)=(2:ℝ)^(2:ℤ):=by norm_num
  rw [hp,hden,←zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
  have heq:((100*magnitudeExponent q:ℕ):ℤ)-2=
      (magnitudeThresholdExponent q:ℤ):=by
    dsimp [magnitudeThresholdExponent]
    omega
  rw [heq,zpow_natCast]

theorem magnitudeThreshold_round_exact (q : Parameters) (b : ℕ) (hb:2≤b) :
    realValue (roundBits b (magnitudeR q^100/4))=magnitudeR q^100/4 := by
  rw [magnitudeThreshold_power]
  simpa only [zpow_natCast] using
    roundBits_exact_powerTwo b hb (magnitudeThresholdExponent q:ℤ)

theorem magnitudeThreshold_neg_round_exact (q : Parameters) (b : ℕ) (hb:2≤b) :
    realValue (roundBits b (-(magnitudeR q^100/4)))=-(magnitudeR q^100/4) := by
  have h:=roundBits_neg_rounded b hb (magnitudeR q^100/4)
  simpa only [magnitudeThreshold_round_exact q b hb] using h

end SchurFormal.ExplicitSchedule
