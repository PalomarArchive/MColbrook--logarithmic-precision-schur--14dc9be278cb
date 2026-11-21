module

public import Schur.GridSeparation

public section
namespace SchurFormal.Gaussian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def gapNetSide (r : ℝ) : ℕ := Nat.ceil (8 / r) + 1

@[expose] noncomputable def gapNetCoordinate (r : ℝ) (i : Fin (gapNetSide r)) : ℝ :=
  -2 + ((i.val : ℝ) + 1 / 2) * (r / 2)

theorem gapNetSide_radius (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (gapNetSide r : ℝ) * r ≤ 10 := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 8 / r by positivity)
  have hm := mul_lt_mul_of_pos_right hc hr
  have hdiv : (8 / r) * r = (8 : ℝ) := div_mul_cancel₀ _ hr.ne'
  dsimp [gapNetSide]
  push_cast
  nlinarith

theorem gapNetCoordinate_cover (r x : ℝ) (hr : 0 < r) (hx0 : -2 ≤ x) (hx1 : x ≤ 2) :
    ∃ i : Fin (gapNetSide r), |x - gapNetCoordinate r i| ≤ r / 4 := by
  let q : ℝ := 2 * (x + 2) / r
  let j : ℕ := Nat.floor q
  have hxadd : 0 ≤ x + 2 := by linarith
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (by norm_num) hxadd) hr.le
  have hqhi : q ≤ 8 / r := by
    dsimp [q]
    exact div_le_div_of_nonneg_right (by linarith : 2 * (x + 2) ≤ 8) hr.le
  have hj : (j : ℝ) ≤ q := Nat.floor_le hq
  have hjhi : q < (j : ℝ) + 1 := Nat.lt_floor_add_one q
  have hjN : j ≤ Nat.ceil (8 / r) := by
    exact_mod_cast hj.trans (hqhi.trans (Nat.le_ceil (8 / r)))
  have hi : j < gapNetSide r := by dsimp [gapNetSide]; omega
  refine ⟨⟨j, hi⟩, ?_⟩
  have hlo : (j : ℝ) * r ≤ 2 * (x + 2) := (le_div_iff₀ hr).mp hj
  have hhi : 2 * (x + 2) < ((j : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hjhi
  apply abs_le.mpr
  dsimp [gapNetCoordinate]
  constructor <;> nlinarith

@[expose] noncomputable def gapNetPoint (r : ℝ)
    (ij : Fin (gapNetSide r) × Fin (gapNetSide r)) : ℂ :=
  ⟨gapNetCoordinate r ij.1, gapNetCoordinate r ij.2⟩

@[expose] noncomputable def gapDiskNet (r : ℝ) : Finset ℂ := by
  classical
  exact (Finset.univ.image (gapNetPoint r)).filter (fun z => ‖z‖ ≤ 3)

theorem gapDiskNet_point_norm (r : ℝ) (z : ℂ) (hz : z ∈ gapDiskNet r) : ‖z‖ ≤ 3 := by
  classical
  exact (Finset.mem_filter.mp hz).2

theorem gapDiskNet_card_nat (r : ℝ) : (gapDiskNet r).card ≤ gapNetSide r ^ 2 := by
  classical
  calc
    _ ≤ (Finset.univ.image (gapNetPoint r)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin (gapNetSide r) × Fin (gapNetSide r))).card :=
      Finset.card_image_le
    _ = gapNetSide r ^ 2 := by simp [pow_two]

theorem gapDiskNet_card (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ((gapDiskNet r).card : ℝ) ≤ 144 / r ^ 2 := by
  have hc : ((gapDiskNet r).card : ℝ) ≤ (gapNetSide r : ℝ) ^ 2 := by
    exact_mod_cast gapDiskNet_card_nat r
  have hnr := gapNetSide_radius r hr hr1
  have hsq := mul_le_mul hnr hnr (by positivity : 0 ≤ (gapNetSide r : ℝ) * r)
    (by norm_num : (0 : ℝ) ≤ 10)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
  nlinarith

end SchurFormal.Gaussian
