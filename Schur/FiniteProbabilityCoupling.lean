module

public import Schur.FairBitEquivalences

public section
namespace SchurFormal
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem uniformFiniteProbability_complement {A : Type*} [Fintype A] [Nonempty A]
    (P : A → Prop) :
    uniformFiniteProbability P + uniformFiniteProbability (fun a => ¬ P a) = 1 := by
  classical
  have hd : Disjoint (finiteEventSet P) (finiteEventSet (fun a => ¬ P a)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (mem_finiteEventSet _ _).mp hb ((mem_finiteEventSet _ _).mp ha)
  have hu : finiteEventSet P ∪ finiteEventSet (fun a => ¬ P a) = Finset.univ := by
    ext a
    simp [Classical.em]
  have hc : (finiteEventSet P).card + (finiteEventSet (fun a => ¬ P a)).card =
      Fintype.card A := by
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
  have hc' : ((finiteEventSet P).card : ℝ) +
      ((finiteEventSet (fun a => ¬ P a)).card : ℝ) = (Fintype.card A : ℝ) := by
    exact_mod_cast hc
  have hne : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := A)
  unfold uniformFiniteProbability
  rw [← add_div, hc', div_self hne]

theorem finiteCoupling_event_toReal {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (N : ℕ) (q : Omega → FairBitTape N)
    (hq : Measurable q) (hlaw : mu.map q = Quantization.fairBitMeasure N)
    (P : FairBitTape N → Prop) :
    (mu {omega | P (q omega)}).toReal = uniformFiniteProbability P := by
  have hm : MeasurableSet {t : FairBitTape N | P t} :=
    (Set.to_countable _).measurableSet
  have hmap : mu {omega | P (q omega)} = Quantization.fairBitMeasure N {t | P t} := by
    calc
      _ = (mu.map q) {t | P t} := (Measure.map_apply hq hm).symm
      _ = _ := by rw [hlaw]
  rw [hmap, Quantization.fairBitMeasure_event_toReal]

theorem finiteCoupling_event_le {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (N : ℕ) (q : Omega → FairBitTape N)
    (hq : Measurable q) (hlaw : mu.map q = Quantization.fairBitMeasure N)
    (P : FairBitTape N → Prop) (p : ℝ) (hp : 0 ≤ p)
    (hbad : mu {omega | P (q omega)} ≤ ENNReal.ofReal p) :
    uniformFiniteProbability P ≤ p := by
  have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hbad
  rwa [finiteCoupling_event_toReal mu N q hq hlaw P, ENNReal.toReal_ofReal hp] at h

theorem finiteCoupling_success {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (N : ℕ) (q : Omega → FairBitTape N)
    (hq : Measurable q) (hlaw : mu.map q = Quantization.fairBitMeasure N)
    (P : FairBitTape N → Prop) (p : ℝ) (hp : 0 ≤ p)
    (hbad : mu {omega | ¬ P (q omega)} ≤ ENNReal.ofReal p) :
    1 - p ≤ uniformFiniteProbability P := by
  have h := finiteCoupling_event_le mu N q hq hlaw (fun t => ¬ P t) p hp hbad
  have hc := uniformFiniteProbability_complement P
  linarith

theorem successProbability_eq_finite {n : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp N : ℕ) (delta : ℝ) :
    successProbability P A kd kp N delta =
      uniformFiniteProbability (GoodOutput P A kd kp N delta) := by
  rfl

theorem successProbability_from_coupling {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) {n : ℕ} (P : Program) (A : Matrix (Fin n) (Fin n) ℂ)
    (kd kp N : ℕ) (delta p : ℝ) (hp : 0 ≤ p)
    (q : Omega → FairBitTape N) (hq : Measurable q)
    (hlaw : mu.map q = Quantization.fairBitMeasure N)
    (hbad : mu {omega | ¬ GoodOutput P A kd kp N delta (q omega)} ≤ ENNReal.ofReal p) :
    successProbability P A kd kp N delta ≥ 1 - p := by
  rw [successProbability_eq_finite]
  exact finiteCoupling_success mu N q hq hlaw _ p hp hbad

end SchurFormal
