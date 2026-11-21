module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite counting for the simultaneous randomly translated grid margin.
The points are fixed independently of the two uniformly selected offsets. -/

public section

namespace SchurFormal

/-- The offset j h/M places one vertical grid line within eta of x. -/
@[expose] noncomputable def GridBadAxis (x h η : ℝ) (M : ℕ) (j : Fin M) : Prop :=
  ∃ k : ℤ, |x - h * ((k : ℝ) + (j.val : ℝ) / (M : ℝ))| ≤ η

@[expose] noncomputable def gridBadAxisOffsets (x h η : ℝ) (M : ℕ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter (GridBadAxis x h η M)

/-- Integer points in an interval of length 2B require at most 2B+2 positions. -/
theorem intInterval_card_le (A B : ℝ) (hB : 0 ≤ B) :
    ((Finset.Icc (Int.ceil (A - B)) (Int.floor (A + B))).card : ℝ) ≤ 2 * B + 2 := by
  let L := Int.ceil (A - B)
  let U := Int.floor (A + B)
  change ((Finset.Icc L U).card : ℝ) ≤ _
  by_cases hLU : L ≤ U + 1
  · have hcard : ((Finset.Icc L U).card : ℤ) = U + 1 - L := Int.card_Icc_of_le L U hLU
    have hcast : ((Finset.Icc L U).card : ℝ) = (U : ℝ) + 1 - (L : ℝ) := by
      exact_mod_cast hcard
    have hfloor : (U : ℝ) ≤ A + B := Int.floor_le _
    have hceil : A - B ≤ (L : ℝ) := Int.le_ceil _
    rw [hcast]
    linarith
  · have hzero : (U + 1 - L).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [Int.card_Icc, hzero]
    norm_num
    linarith

/-- A bad residue has an integer representative in the actual bad interval.
Its residue modulo M recovers the sampled offset, which makes the map injective. -/
theorem gridBadAxis_index (x h η : ℝ) (M : ℕ) (hh : 0 < h) (hM : 0 < M)
    (j : Fin M) (hj : GridBadAxis x h η M j) :
    ∃ ℓ : ℤ,
      ℓ ∈ Finset.Icc (Int.ceil (x * M / h - η * M / h))
        (Int.floor (x * M / h + η * M / h)) ∧
      ℓ % (M : ℤ) = (j.val : ℤ) := by
  obtain ⟨k, hk⟩ := hj
  let ℓ : ℤ := k * (M : ℤ) + (j.val : ℤ)
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hid : x * M / h - (ℓ : ℝ) =
      (x - h * ((k : ℝ) + (j.val : ℝ) / M)) * ((M : ℝ) / h) := by
    dsimp [ℓ]
    push_cast
    field_simp [ne_of_gt hh, ne_of_gt hMr]
    <;> ring
  have hscaled : |x * M / h - (ℓ : ℝ)| ≤ η * M / h := by
    rw [hid, abs_mul, abs_of_pos (div_pos hMr hh)]
    have hmul := mul_le_mul_of_nonneg_right hk (div_pos hMr hh).le
    simpa only [mul_div_assoc] using hmul
  refine ⟨ℓ, ?_, ?_⟩
  · apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      linarith [(abs_le.mp hscaled).2]
    · apply Int.le_floor.mpr
      linarith [(abs_le.mp hscaled).1]
  · have hjlo : 0 ≤ (j.val : ℤ) := by positivity
    have hjhi : (j.val : ℤ) < (M : ℤ) := by exact_mod_cast j.is_lt
    simp [ℓ, Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt hjlo hjhi]

/-- The one-coordinate finite mesh bound, derived without a distributional premise. -/
theorem gridBadAxis_card_le (x h η : ℝ) (M : ℕ)
    (hh : 0 < h) (hη : 0 ≤ η) (hM : 0 < M) :
    ((gridBadAxisOffsets x h η M).card : ℝ) ≤ 2 * η * M / h + 2 := by
  classical
  let S := gridBadAxisOffsets x h η M
  let I := Finset.Icc (Int.ceil (x * M / h - η * M / h))
    (Int.floor (x * M / h + η * M / h))
  have hbad (j : S) : GridBadAxis x h η M j.val :=
    (Finset.mem_filter.mp j.property).2
  let idx (j : S) : ℤ := Classical.choose (gridBadAxis_index x h η M hh hM j.val (hbad j))
  have hidx (j : S) : idx j ∈ I ∧ idx j % (M : ℤ) = (j.val.val : ℤ) :=
    Classical.choose_spec (gridBadAxis_index x h η M hh hM j.val (hbad j))
  let f : S → I := fun j => ⟨idx j, (hidx j).1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    have hval : idx a = idx b := congrArg Subtype.val hab
    have hres : (a.val.val : ℤ) = (b.val.val : ℤ) :=
      (hidx a).2.symm.trans ((congrArg (fun z : ℤ => z % (M : ℤ)) hval).trans (hidx b).2)
    exact_mod_cast hres
  have hcard : S.card ≤ I.card := Finset.card_le_card_of_injective hinj
  have hcardReal : (S.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hcard
  have hB : 0 ≤ η * M / h := by positivity
  have hinterval := intInterval_card_le (x * M / h) (η * M / h) hB
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ (I.card : ℝ) := hcardReal
    _ ≤ 2 * (η * M / h) + 2 := hinterval
    _ = _ := by ring

/-- Bad pairs of independent offset indices, taking the union over every point. -/
@[expose] noncomputable def gridBadOffsets {n : ℕ} (points : Fin n → ℂ)
    (h η : ℝ) (M : ℕ) : Finset (Fin M × Fin M) := by
  classical
  exact Finset.univ.biUnion (fun i : Fin n =>
    ((gridBadAxisOffsets (points i).re h η M).product Finset.univ) ∪
      (Finset.univ.product (gridBadAxisOffsets (points i).im h η M)))

theorem mem_gridBadOffsets {n : ℕ} (points : Fin n → ℂ) (h η : ℝ) (M : ℕ)
    (j : Fin M × Fin M) :
    j ∈ gridBadOffsets points h η M ↔
      ∃ i : Fin n, GridBadAxis (points i).re h η M j.1 ∨ GridBadAxis (points i).im h η M j.2 := by
  classical
  simp [gridBadOffsets, gridBadAxisOffsets]

theorem gridBadOffsets_card_le {n : ℕ} (points : Fin n → ℂ) (h η : ℝ) (M : ℕ)
    (hh : 0 < h) (hη : 0 ≤ η) (hM : 0 < M) :
    ((gridBadOffsets points h η M).card : ℝ) ≤
      (n : ℝ) * ((2 * η * M / h + 2) * M + M * (2 * η * M / h + 2)) := by
  classical
  let E (i : Fin n) := ((gridBadAxisOffsets (points i).re h η M).product Finset.univ) ∪
    (Finset.univ.product (gridBadAxisOffsets (points i).im h η M))
  let Q : ℝ := 2 * η * M / h + 2
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hper (i : Fin n) : ((E i).card : ℝ) ≤ Q * M + M * Q := by
    have hcard := Finset.card_union_le
      ((gridBadAxisOffsets (points i).re h η M).product (Finset.univ : Finset (Fin M)))
      ((Finset.univ : Finset (Fin M)).product (gridBadAxisOffsets (points i).im h η M))
    have hcast : ((E i).card : ℝ) ≤
        (((gridBadAxisOffsets (points i).re h η M).product
          (Finset.univ : Finset (Fin M))).card : ℝ) +
        (((Finset.univ : Finset (Fin M)).product
          (gridBadAxisOffsets (points i).im h η M)).card : ℝ) := by
      exact_mod_cast hcard
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul] at hcast
    have hRe := gridBadAxis_card_le (points i).re h η M hh hη hM
    have hIm := gridBadAxis_card_le (points i).im h η M hh hη hM
    exact hcast.trans (add_le_add
      (mul_le_mul_of_nonneg_right hRe hMr.le)
      (mul_le_mul_of_nonneg_left hIm hMr.le))
  have hnat : (gridBadOffsets points h η M).card ≤ ∑ i : Fin n, (E i).card := by
    change (Finset.univ.biUnion E).card ≤ _
    exact Finset.card_biUnion_le
  have hreal : ((gridBadOffsets points h η M).card : ℝ) ≤ ∑ i : Fin n, ((E i).card : ℝ) := by
    exact_mod_cast hnat
  calc
    _ ≤ ∑ i : Fin n, ((E i).card : ℝ) := hreal
    _ ≤ ∑ _i : Fin n, (Q * M + M * Q) := Finset.sum_le_sum (fun i _ => hper i)
    _ = (n : ℝ) * (Q * M + M * Q) := by
      simp [nsmul_eq_mul]
      ring

/-- Exact fraction of bad pairs when both offset indices are independent uniforms. -/
@[expose] noncomputable def gridFailureProbability {n : ℕ} (points : Fin n → ℂ)
    (h η : ℝ) (M : ℕ) : ℝ :=
  ((gridBadOffsets points h η M).card : ℝ) / (Fintype.card (Fin M × Fin M) : ℝ)

/-- The manuscript's simultaneous grid-margin failure bound, for any fixed points.
No hypothesis supplies a probability estimate or a separation condition. -/
theorem simultaneousGridMargin {n : ℕ} (points : Fin n → ℂ) (h η : ℝ) (M : ℕ)
    (hh : 0 < h) (hη : 0 ≤ η) (hM : 0 < M) :
    gridFailureProbability points h η M ≤ 4 * n * η / h + 4 * n / M := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hden : (Fintype.card (Fin M × Fin M) : ℝ) = (M : ℝ) * M := by simp
  unfold gridFailureProbability
  rw [hden]
  apply (div_le_iff₀ (mul_pos hMr hMr)).2
  calc
    _ ≤ (n : ℝ) * ((2 * η * M / h + 2) * M + M * (2 * η * M / h + 2)) :=
      gridBadOffsets_card_le points h η M hh hη hM
    _ = _ := by
      field_simp [ne_of_gt hh, ne_of_gt hMr]
      <;> ring

end SchurFormal
