module
public import Schur.SourceCellCuts
public import Schur.GridMidpointExact
public section
namespace SchurFormal.SubdivisionValue
open CellSubdivision
set_option backward.isDefEq.respectTransparency false

theorem axisEndpoint_grid (alpha : ℝ) (depth H : ℕ) (a : ℤ)
    (hH : 1 ≤ H) (hdepth : depth ≤ H) :
    ∃j : ℤ,axisEndpoint alpha depth a=alpha+(8/(2:ℝ)^H)*(j:ℝ) := by
  let j : ℤ := -(2:ℤ)^(H-1)+a*(2:ℤ)^(H-depth)
  have hp1 : (2:ℝ)^H=(2:ℝ)^(H-1)*2 := by
    rw [←pow_succ]
    congr 1
    omega
  have hp2 : (2:ℝ)^H=(2:ℝ)^(H-depth)*(2:ℝ)^depth := by
    rw [←pow_add]
    congr 1
    omega
  have hs1 : (8/(2:ℝ)^H)*(2:ℝ)^(H-1)=4 := by
    rw [hp1]
    field_simp <;> norm_num
  have hs2 : (8/(2:ℝ)^H)*(2:ℝ)^(H-depth)=8/(2:ℝ)^depth := by
    rw [hp2]
    field_simp
  refine ⟨j,?_⟩
  dsimp only [axisEndpoint,j]
  push_cast
  calc
    alpha-4+8*(a:ℝ)/(2:ℝ)^depth =
      alpha-(8/(2:ℝ)^H)*(2:ℝ)^(H-1)+(a:ℝ)*((8/(2:ℝ)^H)*(2:ℝ)^(H-depth)) := by
        rw [hs1,hs2]
        ring
    _ = _ := by ring

theorem axis_grid_index_bound (alpha x : ℝ) (H : ℕ) (j : ℤ)
    (heq : x=alpha+(8/(2:ℝ)^H)*(j:ℝ))
    (hlo : alpha-4 ≤ x) (hhi : x ≤ alpha+4) :
    |j| ≤ (2:ℤ)^H := by
  have hp : 0 < 8/(2:ℝ)^H := by positivity
  have hs : (8/(2:ℝ)^H)*(2:ℝ)^H=8 := by field_simp
  have hjlo : -(2:ℝ)^H ≤ (j:ℝ) := by
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hp
    rw [heq] at hlo
    nlinarith
  have hjhi : (j:ℝ) ≤ (2:ℝ)^H := by
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hp
    rw [heq] at hhi
    nlinarith
  have habs : |(j:ℝ)| ≤ (2:ℝ)^H := abs_le.mpr ⟨hjlo,hjhi⟩
  exact_mod_cast habs

theorem axisDyadic_grid_endpoints (lo hi alpha : ℝ) (depth H : ℕ)
    (h : AxisDyadic lo hi alpha depth) (hH : 1 ≤ H) (hdepth : depth ≤ H)
    (hlo : alpha-4 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ alpha+4) :
    ∃j l : ℤ,lo=alpha+(8/(2:ℝ)^H)*(j:ℝ) ∧
      hi=alpha+(8/(2:ℝ)^H)*(l:ℝ) ∧ |j| ≤ (2:ℤ)^H ∧ |l| ≤ (2:ℤ)^H := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨j,hj⟩ := axisEndpoint_grid alpha depth H a hH hdepth
  obtain ⟨l,hl⟩ := axisEndpoint_grid alpha depth H (a+1) hH hdepth
  have hj' : lo=alpha+(8/(2:ℝ)^H)*(j:ℝ) := ha.trans hj
  have hl' : hi=alpha+(8/(2:ℝ)^H)*(l:ℝ) := hb.trans hl
  exact ⟨j,l,hj',hl',axis_grid_index_bound alpha lo H j hj' hlo (by linarith),
    axis_grid_index_bound alpha hi H l hl' (by linarith) hhi⟩

theorem rounded_axis_midpoint_exact (b H m depth : ℕ) (j : Fin (2^m))
    (lo hi : ℝ) (hb : 2 ≤ b) (hsize : H+m+4 ≤ b) (hH : 1 ≤ H)
    (hdepth : depth ≤ H)
    (haxis : AxisDyadic lo hi (8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)) depth)
    (hlo : 8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)-4 ≤ lo)
    (horder : lo ≤ hi)
    (hhi : hi ≤ 8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)+4) :
    realValue (roundBits b (realValue (roundBits b (lo+hi))/2))=(lo+hi)/2 := by
  let alpha := 8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)
  obtain ⟨k,l,hk,hl,hkb,hlb⟩ := axisDyadic_grid_endpoints lo hi alpha depth H haxis hH hdepth hlo horder hhi
  have hscale : 8/(2:ℝ)^H=8*(2:ℝ)^(-(H:ℤ)) := by
    simp only [zpow_neg,zpow_natCast,div_eq_mul_inv]
  have hx : lo=8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m+(k:ℝ)) := by
    rw [hk,hscale]
    dsimp [alpha]
    ring
  have hy : hi=8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m+(l:ℝ)) := by
    rw [hl,hscale]
    dsimp [alpha]
    ring
  rw [hx,hy]
  exact rounded_grid_midpoint_exact b H m hb hsize j k l hkb hlb

theorem rounded_levelPath_midpoint_exact (b H m : ℕ) (jx jy : Fin (2^m))
    (choices : ℕ→Bool) (k : ℕ) (hb : 2 ≤ b) (hsize : H+m+4 ≤ b)
    (hH : 1 ≤ H) (hk : k < 2*H) :
    let alphaX := 8*(2:ℝ)^(-(H:ℤ))*((jx.val:ℝ)/(2:ℝ)^m)
    let alphaY := 8*(2:ℝ)^(-(H:ℤ))*((jy.val:ℝ)/(2:ℝ)^m)
    let C := levelPath (rootCell alphaX alphaY) choices k
    let lo := if levelHorizontal k then C.lowerY else C.lowerX
    let hi := if levelHorizontal k then C.upperY else C.upperX
    realValue (roundBits b (realValue (roundBits b (lo+hi))/2))=C.midpoint (levelHorizontal k) := by
  dsimp only
  let alphaX := 8*(2:ℝ)^(-(H:ℤ))*((jx.val:ℝ)/(2:ℝ)^m)
  let alphaY := 8*(2:ℝ)^(-(H:ℤ))*((jy.val:ℝ)/(2:ℝ)^m)
  let C := levelPath (rootCell alphaX alphaY) choices k
  obtain ⟨hx,hy⟩ := levelPath_dyadic alphaX alphaY choices k
  obtain ⟨hx0,hx1,hx2,hy0,hy1,hy2⟩ := levelPath_within alphaX alphaY choices k
  change alphaX-4 ≤ C.lowerX at hx0
  change C.upperX ≤ alphaX+4 at hx2
  change alphaY-4 ≤ C.lowerY at hy0
  change C.upperY ≤ alphaY+4 at hy2
  cases hh : levelHorizontal k with
  | false =>
    simp only [hh,Bool.false_eq_true,ite_false,Cell.midpoint]
    exact rounded_axis_midpoint_exact b H m ((k+1)/2) jx C.lowerX C.upperX hb hsize hH
      (by omega) hx hx0 hx1 hx2
  | true =>
    simp only [hh,ite_true,Cell.midpoint]
    exact rounded_axis_midpoint_exact b H m (k/2) jy C.lowerY C.upperY hb hsize hH
      (by omega) hy hy0 hy1 hy2
end SchurFormal.SubdivisionValue
