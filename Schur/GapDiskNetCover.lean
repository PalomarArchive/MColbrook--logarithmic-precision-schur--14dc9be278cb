module

public import Schur.GapDiskNetBasic

public section
namespace SchurFormal.Gaussian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem gapNetPoint_cover (r : ℝ) (hr : 0 < r) (x : ℂ) (hx : ‖x‖ ≤ 2) :
    ∃ ij : Fin (gapNetSide r) × Fin (gapNetSide r), ‖x - gapNetPoint r ij‖ ≤ r / 2 := by
  have hxre := abs_le.mp ((Complex.abs_re_le_norm x).trans hx)
  have hxim := abs_le.mp ((Complex.abs_im_le_norm x).trans hx)
  obtain ⟨i, hi⟩ := gapNetCoordinate_cover r x.re hr hxre.1 hxre.2
  obtain ⟨j, hj⟩ := gapNetCoordinate_cover r x.im hr hxim.1 hxim.2
  refine ⟨(i, j), ?_⟩
  have hri : (x.re - gapNetCoordinate r i) ^ 2 ≤ (r / 4) ^ 2 := by
    have hs := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ r / 4 by positivity)).mpr hi
    simpa only [sq_abs] using hs
  have hrj : (x.im - gapNetCoordinate r j) ^ 2 ≤ (r / 4) ^ 2 := by
    have hs := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ r / 4 by positivity)).mpr hj
    simpa only [sq_abs] using hs
  have hn : ‖x - gapNetPoint r (i, j)‖ ^ 2 =
      (x.re - gapNetCoordinate r i) ^ 2 + (x.im - gapNetCoordinate r j) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [gapNetPoint, pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ r / 2 by positivity)).mp
  nlinarith [sq_nonneg r]

theorem gapDiskNet_cover (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (x : ℂ) (hx : ‖x‖ ≤ 2) :
    ∃ z ∈ gapDiskNet r, ‖x - z‖ ≤ r / 2 := by
  classical
  obtain ⟨ij, hij⟩ := gapNetPoint_cover r hr x hx
  let z := gapNetPoint r ij
  have hz : ‖z‖ ≤ 3 := by
    have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc
        ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    linarith
  refine ⟨z, ?_, hij⟩
  change z ∈ (Finset.univ.image (gapNetPoint r)).filter (fun w => ‖w‖ ≤ 3)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ij, Finset.mem_univ _, rfl⟩, hz⟩

theorem gapDiskNet_pair_cover (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (x y : ℂ) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hxy : ‖x - y‖ ≤ r) :
    ∃ z ∈ gapDiskNet r, ‖x - z‖ ≤ r ∧ ‖y - z‖ ≤ r := by
  let m : ℂ := (x + y) / 2
  have hm : ‖m‖ ≤ 2 := by
    calc
      ‖m‖ = ‖x + y‖ / 2 := by
        dsimp only [m]
        rw [norm_div, Complex.norm_two]
      _ ≤ (‖x‖ + ‖y‖) / 2 := div_le_div_of_nonneg_right (norm_add_le x y) (by norm_num)
      _ ≤ 2 := by linarith
  obtain ⟨z, hz, hdist⟩ := gapDiskNet_cover r hr hr1 m hm
  have hxm : ‖x - m‖ = ‖x - y‖ / 2 := by
    have he : x - m = (x - y) / 2 := by dsimp [m]; ring
    rw [he, norm_div, Complex.norm_two]
  have hym : ‖y - m‖ = ‖x - y‖ / 2 := by
    have he : y - m = (y - x) / 2 := by dsimp [m]; ring
    rw [he, norm_div, Complex.norm_two, norm_sub_rev y x]
  have htriX := norm_add_le (x - m) (m - z)
  have htriY := norm_add_le (y - m) (m - z)
  have heX : (x - m) + (m - z) = x - z := by abel
  have heY : (y - m) + (m - z) = y - z := by abel
  rw [heX, hxm] at htriX
  rw [heY, hym] at htriY
  exact ⟨z, hz, by linarith, by linarith⟩

end SchurFormal.Gaussian
