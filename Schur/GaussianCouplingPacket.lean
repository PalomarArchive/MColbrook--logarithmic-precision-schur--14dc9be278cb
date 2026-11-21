module
public import Schur.GaussianBitCoupling
public import Schur.SamplerWordCoupling

/-! The actual little-endian physical packet sampler, coupled pointwise
to its continuous Box--Muller source. -/

public section
namespace SchurFormal
open Quantization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def sampleGaussianPacket (b J ell m : ℕ)
    (bits : FairBitTape (m + m)) : Option ℂ :=
  samplerWordEntry b J ell m
    (wordOfBits (bitTapeSplit m m bits).1).val
    (wordOfBits (bitTapeSplit m m bits).2).val

@[expose] noncomputable def sampleGaussianArray (K b J ell m : ℕ)
    (bits : FairBitTape (K * (m + m))) : Fin K → Option ℂ :=
  fun k => sampleGaussianPacket b J ell m (bitTapeChunks K (m + m) bits k)

theorem sampleGaussianPacket_coupled (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (m : ℕ) (u : ℝ × ℝ) (hu : u.1 ∈ Set.Ioo 0 1 ∧ u.2 ∈ Set.Ioo 0 1)
    (hu0 : 3 * dyadicValue ell ≤ u.1) (hu1 : u.1 ≤ 1 - 3 * dyadicValue ell)
    (hmesh : 1 / ((2 ^ m : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    ∃ z : ℂ, sampleGaussianPacket b (samplerSeriesCount ell zeta) ell m
      (quantizedPair m u) = some z ∧
      ‖z - Gaussian.boxMuller u‖ ≤ zeta ∧
      ‖Gaussian.boxMuller u‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
  have hendpoint (x : ℝ) :
      samplerEndpoint m (leftIndex (2 ^ m) x) = leftEndpoint (2 ^ m) x := by
    simp [samplerEndpoint, leftEndpoint]
  have hm : 0 < 2 ^ m := by positivity
  have hj1 := leftIndex_lt hm hu.1
  have hj2 := leftIndex_lt hm hu.2
  have hr := leftEndpoint_mesh hm hu.1.1.le
  have ha := leftEndpoint_mesh hm hu.2.1.le
  have hxu := (leftEndpoint_bounds hm hu.1.1.le).1
  have hangle : |u.2 - leftEndpoint (2 ^ m) u.2| ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by
    rw [abs_of_nonneg ha.1]
    exact ha.2.le
  rw [← hendpoint u.1] at hxu hr
  rw [← hendpoint u.2] at hangle
  have he := samplerWordEntry_coupled b hb ell hell zeta hz hz1 m
    (leftIndex (2 ^ m) u.1) (leftIndex (2 ^ m) u.2) hj1 hj2 u.1 u.2
    (1 / ((2 ^ m : ℕ) : ℝ)) hu0 hu1 hxu hr.2.le hangle hmesh hprecision
  simpa only [sampleGaussianPacket, quantizedPair, Equiv.apply_symm_apply,
    quantizedBits_word_index m u.1 hu.1, quantizedBits_word_index m u.2 hu.2] using he

theorem sampleGaussianArray_coupled (K b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (m : ℕ) (u : Fin K → ℝ × ℝ)
    (hu : ∀ k, (u k).1 ∈ Set.Ioo 0 1 ∧ (u k).2 ∈ Set.Ioo 0 1)
    (hlo : ∀ k, 3 * dyadicValue ell ≤ (u k).1)
    (hhi : ∀ k, (u k).1 ≤ 1 - 3 * dyadicValue ell)
    (hmesh : 1 / ((2 ^ m : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    ∀ k, ∃ z : ℂ,
      sampleGaussianArray K b (samplerSeriesCount ell zeta) ell m (gaussianBits K m u) k =
        some z ∧ ‖z - Gaussian.boxMuller (u k)‖ ≤ zeta ∧
      ‖Gaussian.boxMuller (u k)‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
  intro k
  have h := sampleGaussianPacket_coupled b hb ell hell zeta hz hz1 m (u k)
    (hu k) (hlo k) (hhi k) hmesh hprecision
  simpa only [sampleGaussianArray, gaussianBits, Equiv.apply_symm_apply, quantizedPairs] using h

#print axioms sampleGaussianPacket_coupled
#print axioms sampleGaussianArray_coupled
end SchurFormal
