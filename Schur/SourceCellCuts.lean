module
public import Schur.DyadicCellGeometry
public import Schur.ShiftedSign
public section
namespace SchurFormal.SubdivisionValue
open CellSubdivision ShiftedSign
set_option backward.isDefEq.respectTransparency false

@[expose] def CellWithin (C root : Cell) : Prop :=
  root.lowerX ≤ C.lowerX ∧ C.lowerX ≤ C.upperX ∧ C.upperX ≤ root.upperX ∧
    root.lowerY ≤ C.lowerY ∧ C.lowerY ≤ C.upperY ∧ C.upperY ≤ root.upperY

theorem rootCell_within (alphaX alphaY : ℝ) :
    CellWithin (rootCell alphaX alphaY) (rootCell alphaX alphaY) := by
  dsimp [CellWithin,rootCell]
  exact ⟨le_rfl,by linarith,le_rfl,le_rfl,by linarith,le_rfl⟩

theorem cellWithin_bisect (C root : Cell) (h : CellWithin C root) (horizontal lower : Bool) :
    CellWithin (C.bisect horizontal lower) root := by
  rcases h with ⟨hx0,hx1,hx2,hy0,hy1,hy2⟩
  cases horizontal <;> cases lower <;>
    simp only [CellWithin,Cell.bisect,Cell.midpoint,Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem levelPath_within (alphaX alphaY : ℝ) (choices : ℕ→Bool) (k : ℕ) :
    CellWithin (levelPath (rootCell alphaX alphaY) choices k) (rootCell alphaX alphaY) := by
  induction k with
  | zero => exact rootCell_within alphaX alphaY
  | succ k ih => exact cellWithin_bisect _ _ ih _ _

theorem levelPath_midpoint_bound (alphaX alphaY : ℝ)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1) (choices : ℕ→Bool) (k : ℕ) :
    |(levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k)| ≤ 5 := by
  obtain ⟨hx0,hx1,hx2,hy0,hy1,hy2⟩ := levelPath_within alphaX alphaY choices k
  rcases abs_le.mp hx with ⟨hxl,hxu⟩
  rcases abs_le.mp hy with ⟨hyl,hyu⟩
  change alphaX-4 ≤ (levelPath (rootCell alphaX alphaY) choices k).lowerX at hx0
  change (levelPath (rootCell alphaX alphaY) choices k).upperX ≤ alphaX+4 at hx2
  change alphaY-4 ≤ (levelPath (rootCell alphaX alphaY) choices k).lowerY at hy0
  change (levelPath (rootCell alphaX alphaY) choices k).upperY ≤ alphaY+4 at hy2
  rw [abs_le]
  cases hh : levelHorizontal k <;> simp only [Cell.midpoint,hh,Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨by linarith,by linarith⟩

theorem coordinate_difference_le (horizontal : Bool) (x y : ℂ) :
    |(orientationScalar horizontal*x).re-(orientationScalar horizontal*y).re| ≤ ‖x-y‖ := by
  have hh := Complex.abs_re_le_norm (orientationScalar horizontal*(x-y))
  rw [norm_mul] at hh
  have hrot : ‖orientationScalar horizontal‖=1 := by cases horizontal <;> simp [orientationScalar]
  rw [hrot,one_mul,mul_sub,Complex.sub_re] at hh
  exact hh

theorem levelPath_cut_separation {n m : ℕ} (alphaX alphaY eta : ℝ) (H k : ℕ)
    (choices : ℕ→Bool) (hk : k < 2*H) (heta : 0 ≤ eta)
    (lam0 : Fin n→ℂ) (lam : Fin m→ℂ) (labels : Fin m→Fin n)
    (hmatch : ∀ i,‖lam i-lam0 (labels i)‖ ≤ eta/4)
    (hgrid : ∀ i (j : ℤ),
      eta ≤ |(lam0 i).re-(alphaX+(8/(2:ℝ)^H)*(j : ℝ))| ∧
      eta ≤ |(lam0 i).im-(alphaY+(8/(2:ℝ)^H)*(j : ℝ))|) :
    ∀ i,eta/2 ≤ |(shiftedEigenvalues (levelHorizontal k) lam
      ((levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k)) i).re| := by
  obtain ⟨j,hcut⟩ := levelPath_midpoint_grid alphaX alphaY choices k H hk
  intro i
  have hclose := (coordinate_difference_le (levelHorizontal k) (lam i) (lam0 (labels i))).trans (hmatch i)
  have hold : eta ≤ |(orientationScalar (levelHorizontal k)*lam0 (labels i)).re-
      ((levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k))| := by
    rw [hcut]
    have hgg := hgrid (labels i) j
    cases hh : levelHorizontal k with
    | false => simpa [hh,orientationScalar] using hgg.1
    | true => simpa [hh,orientationScalar,Complex.mul_re] using hgg.2
  have ht : |(orientationScalar (levelHorizontal k)*lam0 (labels i)).re-
      ((levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k))| ≤
      |(orientationScalar (levelHorizontal k)*lam i).re-
        (orientationScalar (levelHorizontal k)*lam0 (labels i)).re|+
      |(orientationScalar (levelHorizontal k)*lam i).re-
        ((levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k))| := by
    have hh := norm_add_le
      ((orientationScalar (levelHorizontal k)*lam0 (labels i)).re-
        (orientationScalar (levelHorizontal k)*lam i).re)
      ((orientationScalar (levelHorizontal k)*lam i).re-
        ((levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k)))
    simpa only [sub_add_sub_cancel,Real.norm_eq_abs,abs_sub_comm] using hh
  simp only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re]
  linarith

theorem rootCell_contains_norm (alphaX alphaY : ℝ) (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 2) : (rootCell alphaX alphaY).contains z := by
  have hzr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hzi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hxr := abs_le.mp hx
  have hyr := abs_le.mp hy
  exact ⟨by dsimp [rootCell]; linarith,by dsimp [rootCell]; linarith,
    by dsimp [rootCell]; linarith,by dsimp [rootCell]; linarith⟩
end SchurFormal.SubdivisionValue
