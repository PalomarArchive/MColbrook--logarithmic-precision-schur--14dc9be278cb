module
public import Schur.FreshPacketGlobal
public import Schur.FullCapFreshPackets
public import Schur.RequestedFailureLedger
public section
namespace SchurFormal.MainProof
open RandomWordVM ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem fresh_factor_initial_segment (a b c:ℕ) (tape:FairBitTape (a+(b+c))):
    (freshPacketFactor a b c tape).1=segmentTape tape 0 a:=by
  funext i
  rw [freshPacketFactor_prefix]
  have hi:i.val<a+(b+c):=by have:=i.isLt;omega
  simp only [segmentTape,tapeBit,Nat.zero_add,dif_pos hi]
  apply congrArg tape
  apply Fin.ext
  rfl

@[expose] noncomputable def prefixGridBad {cap n first:ℕ}
    (points:FairBitTape first→Fin n→ℂ) (spacing eta:ℝ) (m:ℕ) (tape:FairBitTape cap):Prop:=
  gridPairOfBits m (segmentTape tape first (m+m)) ∈
    gridBadOffsets (points (segmentTape tape 0 first)) spacing eta (2^m)

theorem full_grid_failure_probability {cap n first:ℕ}
    (points:FairBitTape first→Fin n→ℂ) (spacing eta:ℝ) (m:ℕ)
    (hspacing:0<spacing) (heta:0≤eta) (hfit:first+(m+m)≤cap):
    uniformFiniteProbability (prefixGridBad (cap:=cap) points spacing eta m)≤
      4*(n:ℝ)*eta/spacing+4*(n:ℝ)/(2:ℝ)^m:=by
  obtain ⟨extra,hExtra⟩:=Nat.exists_eq_add_of_le hfit
  have he:cap=first+((m+m)+extra):=by omega
  clear hExtra
  subst cap
  have hh:=globalFreshGridMargin points spacing eta m extra hspacing heta
  change uniformFiniteProbability (fun tape=>gridPairOfBits m (segmentTape tape first (m+m)) ∈ gridBadOffsets (points (segmentTape tape 0 first)) spacing eta (2^m))≤_
  simpa only [fresh_factor_initial_segment,freshPacketFactor_segment] using hh

theorem requested_full_grid_failure_probability {cap n first:ℕ}
    (points:FairBitTape first→Fin n→ℂ) (kd kp:ℕ) (hv:Valid n kd kp)
    (hfit:first+((requestParameters n kd kp).mG+(requestParameters n kd kp).mG)≤cap):
    let p:=requestParameters n kd kp
    uniformFiniteProbability (prefixGridBad (cap:=cap) points p.gridStep p.eta p.mG)≤
      4*(n:ℝ)*p.eta/p.gridStep+4*(n:ℝ)/(2:ℝ)^p.mG:=by
  have hs:0<(requestParameters n kd kp).gridStep:=by
    change 0<8*dyadicValue (requestParameters n kd kp).H
    unfold dyadicValue
    positivity
  have he:0≤(requestParameters n kd kp).eta:=(requested_split_parameter_bounds n kd kp hv).1.le
  exact full_grid_failure_probability points _ _ _ hs he hfit

theorem grid_packet_avoids_all_lines {n M:ℕ} (points:Fin n→ℂ) (spacing eta:ℝ)
    (packet:Fin M×Fin M) (good:packet∉gridBadOffsets points spacing eta M):
    ∀i (k:ℤ),
      eta≤|(points i).re-(spacing*((packet.1.val:ℝ)/M)+spacing*(k:ℝ))| ∧
      eta≤|(points i).im-(spacing*((packet.2.val:ℝ)/M)+spacing*(k:ℝ))|:=by
  intro i k
  constructor
  · by_contra hh
    apply good
    apply (mem_gridBadOffsets points spacing eta M packet).mpr
    refine ⟨i,Or.inl ⟨k,?_⟩⟩
    have he:spacing*((k:ℝ)+(packet.1.val:ℝ)/M)=
        spacing*((packet.1.val:ℝ)/M)+spacing*(k:ℝ):=by ring
    rw [he]
    exact (lt_of_not_ge hh).le
  · by_contra hh
    apply good
    apply (mem_gridBadOffsets points spacing eta M packet).mpr
    refine ⟨i,Or.inr ⟨k,?_⟩⟩
    have he:spacing*((k:ℝ)+(packet.2.val:ℝ)/M)=
        spacing*((packet.2.val:ℝ)/M)+spacing*(k:ℝ):=by ring
    rw [he]
    exact (lt_of_not_ge hh).le

theorem finite_grid_offset_abs_le_one (spacing:ℝ) (hs:0≤spacing) (hs1:spacing≤1)
    {M:ℕ} (j:Fin M):|spacing*((j.val:ℝ)/M)|≤1:=by
  have hM:0<(M:ℝ):=Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hj0:0≤(j.val:ℝ)/M:=div_nonneg (Nat.cast_nonneg _) hM.le
  have hj1:(j.val:ℝ)/M≤1:=by
    apply (div_le_one₀ hM).mpr
    exact_mod_cast j.isLt.le
  rw [abs_of_nonneg (mul_nonneg hs hj0)]
  exact (mul_le_mul hs1 hj1 hj0 (by norm_num:(0:ℝ)≤1)).trans (by norm_num)

end SchurFormal.MainProof
