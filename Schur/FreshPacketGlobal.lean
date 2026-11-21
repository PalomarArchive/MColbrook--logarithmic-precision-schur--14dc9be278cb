module
public import Schur.FreshPacketCylinders
public section
namespace SchurFormal
open AdaptiveHistory
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem freshPacket_global_failure_probability (a b c : ℕ)
    (E : FairBitTape a → FairBitTape b → Prop) (q : ℝ)
    (hE : ∀ anchor, uniformFiniteProbability (E anchor) ≤ q) :
    uniformFiniteProbability (fun tape : FairBitTape (a+(b+c)) =>
      E (freshPacketFactor a b c tape).1 (freshPacketFactor a b c tape).2.1) ≤ q := by
  classical
  have hcount := conditional_failure_count
    (fun tape : FairBitTape (a+(b+c)) => (freshPacketFactor a b c tape).1)
    (fun tape => E (freshPacketFactor a b c tape).1
      (freshPacketFactor a b c tape).2.1) q (fun anchor => by
      have h := freshPacket_conditional_indicator_count a b c anchor E q (hE anchor)
      have heq :
          (∑ tape : FairBitTape (a+(b+c)),
            if (freshPacketFactor a b c tape).1=anchor then
              (if E (freshPacketFactor a b c tape).1
                (freshPacketFactor a b c tape).2.1 then (1 : ℝ) else 0) else 0)=
          (∑ tape : FairBitTape (a+(b+c)),
            if (freshPacketFactor a b c tape).1=anchor then
              (if E anchor (freshPacketFactor a b c tape).2.1 then (1 : ℝ) else 0)
            else 0) := by
        apply Finset.sum_congr rfl
        intro tape _
        by_cases hp : (freshPacketFactor a b c tape).1=anchor <;> simp [hp]
      rw [heq]
      exact h)
  rw [indicator_sum_eq_card] at hcount
  unfold uniformFiniteProbability
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hcount

theorem globalFreshGridMargin {a n : ℕ} (points : FairBitTape a → Fin n → ℂ)
    (h eta : ℝ) (k c : ℕ) (hh : 0<h) (heta : 0≤eta) :
    uniformFiniteProbability (fun tape : FairBitTape (a+((k+k)+c)) =>
      gridPairOfBits k (freshPacketFactor a (k+k) c tape).2.1 ∈
        gridBadOffsets (points (freshPacketFactor a (k+k) c tape).1) h eta (2^k)) ≤
      4*(n : ℝ)*eta/h+4*(n : ℝ)/(2 : ℝ)^k := by
  exact freshPacket_global_failure_probability a (k+k) c
    (fun anchor packet=>gridPairOfBits k packet ∈ gridBadOffsets (points anchor) h eta (2^k))
    (4*(n : ℝ)*eta/h+4*(n : ℝ)/(2 : ℝ)^k)
    (fun anchor=>bitGridMargin (points anchor) h eta k hh heta)

end SchurFormal
