module
public import Schur.FreshPacketCylinders
public import Schur.BitWordArithmetic

/-! Fresh packet counts on the actual capped tape, at an arbitrary used-bit
offset. Packet fit makes every extracted bit an original physical tape bit. -/

public section
namespace SchurFormal
open RandomWordVM
set_option autoImplicit false

theorem fullPrefix_iff_factor_eq (a b c : ℕ)
    (tape anchor : FairBitTape (a + (b + c))) :
    (∀ j : Fin (a + (b + c)), j.val < a → tape j = anchor j) ↔
      (freshPacketFactor a b c tape).1 = (freshPacketFactor a b c anchor).1 := by
  constructor
  · intro h
    funext i
    rw [freshPacketFactor_prefix, freshPacketFactor_prefix]
    exact h (Fin.castAdd (b + c) i) i.isLt
  · intro h j hj
    have hi := congrFun h (⟨j.val, hj⟩ : Fin a)
    rw [freshPacketFactor_prefix, freshPacketFactor_prefix] at hi
    exact hi

theorem freshPacketFactor_segment (a b c : ℕ) (tape : FairBitTape (a + (b + c))) :
    (freshPacketFactor a b c tape).2.1 = segmentTape tape a b := by
  funext i
  rw [freshPacketFactor_packet]
  have hi : a + i.val < a + (b + c) := by omega
  simp [segmentTape, tapeBit, hi]
  apply congrArg tape
  apply Fin.ext
  rfl

theorem segmentTape_conditional_failure_count {cap : ℕ} (a b : ℕ)
    (hfit : a + b ≤ cap) (anchor : FairBitTape cap)
    (E : FairBitTape b → Prop) [DecidablePred E] (q : ℝ)
    (hE : uniformFiniteProbability E ≤ q) :
    (∑ tape : FairBitTape cap,
      if ∀ j : Fin cap, j.val < a → tape j = anchor j then
        (if E (segmentTape tape a b) then (1 : ℝ) else 0) else 0) ≤
      q * ∑ tape : FairBitTape cap,
        if ∀ j : Fin cap, j.val < a → tape j = anchor j then (1 : ℝ) else 0 := by
  classical
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hfit
  have hcap : cap = a + (b + c) := by omega
  clear hc
  subst cap
  have h := freshPacket_conditional_indicator_count a b c
    (freshPacketFactor a b c anchor).1 (fun _ packet => E packet) q hE
  simpa only [← fullPrefix_iff_factor_eq, freshPacketFactor_segment] using h

#print axioms fullPrefix_iff_factor_eq
#print axioms freshPacketFactor_segment
#print axioms segmentTape_conditional_failure_count
end SchurFormal
