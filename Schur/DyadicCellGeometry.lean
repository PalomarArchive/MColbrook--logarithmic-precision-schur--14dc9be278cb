module
public import Schur.SubdivisionCellDepth
public section
namespace SchurFormal.SubdivisionValue
open CellSubdivision
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def axisEndpoint (alpha : ℝ) (depth : ℕ) (j : ℤ) : ℝ :=
  alpha-4+8*(j : ℝ)/(2:ℝ)^depth

@[expose] def AxisDyadic (lo hi alpha : ℝ) (depth : ℕ) : Prop :=
  ∃ j : ℤ,lo=axisEndpoint alpha depth j ∧ hi=axisEndpoint alpha depth (j+1)

theorem axisEndpoint_even (alpha : ℝ) (depth : ℕ) (j : ℤ) :
    axisEndpoint alpha (depth+1) (2*j)=axisEndpoint alpha depth j := by
  simp only [axisEndpoint,Int.cast_mul,Int.cast_ofNat,pow_succ]
  field_simp <;> ring

theorem axisEndpoint_midpoint (alpha : ℝ) (depth : ℕ) (j : ℤ) :
    (axisEndpoint alpha depth j+axisEndpoint alpha depth (j+1))/2=
      axisEndpoint alpha (depth+1) (2*j+1) := by
  simp only [axisEndpoint,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat,pow_succ]
  field_simp <;> ring

theorem axisDyadic_bisect (lo hi alpha : ℝ) (depth : ℕ)
    (h : AxisDyadic lo hi alpha depth) (lower : Bool) :
    AxisDyadic (if lower then lo else (lo+hi)/2)
      (if lower then (lo+hi)/2 else hi) alpha (depth+1) := by
  obtain ⟨j,rfl,rfl⟩ := h
  cases lower with
  | false =>
    refine ⟨2*j+1,axisEndpoint_midpoint alpha depth j,?_⟩
    rw [show (2*j+1)+1=2*(j+1) by ring,axisEndpoint_even]
    simp
  | true =>
    exact ⟨2*j,(axisEndpoint_even alpha depth j).symm,
      by simpa using axisEndpoint_midpoint alpha depth j⟩

@[expose] def CellDyadic (C : Cell) (alphaX alphaY : ℝ) (dx dy : ℕ) : Prop :=
  AxisDyadic C.lowerX C.upperX alphaX dx ∧ AxisDyadic C.lowerY C.upperY alphaY dy

theorem rootCell_dyadic (alphaX alphaY : ℝ) :
    CellDyadic (rootCell alphaX alphaY) alphaX alphaY 0 0 := by
  constructor
  · exact ⟨0,by simp [rootCell,axisEndpoint],by simp [rootCell,axisEndpoint]; ring⟩
  · exact ⟨0,by simp [rootCell,axisEndpoint],by simp [rootCell,axisEndpoint]; ring⟩

theorem cellDyadic_bisect (C : Cell) (alphaX alphaY : ℝ) (dx dy : ℕ)
    (h : CellDyadic C alphaX alphaY dx dy) (horizontal lower : Bool) :
    CellDyadic (C.bisect horizontal lower) alphaX alphaY
      (if horizontal then dx else dx+1) (if horizontal then dy+1 else dy) := by
  rcases h with ⟨hx,hy⟩
  cases horizontal <;> cases lower <;>
    simp only [CellDyadic,Cell.bisect,Cell.midpoint,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨by simpa using axisDyadic_bisect _ _ _ _ hx false,hy⟩
  · exact ⟨by simpa using axisDyadic_bisect _ _ _ _ hx true,hy⟩
  · exact ⟨hx,by simpa using axisDyadic_bisect _ _ _ _ hy false⟩
  · exact ⟨hx,by simpa using axisDyadic_bisect _ _ _ _ hy true⟩

theorem levelPath_dyadic (alphaX alphaY : ℝ) (choices : ℕ→Bool) (k : ℕ) :
    CellDyadic (levelPath (rootCell alphaX alphaY) choices k) alphaX alphaY ((k+1)/2) (k/2) := by
  induction k with
  | zero => exact rootCell_dyadic alphaX alphaY
  | succ k ih =>
    have hb := cellDyadic_bisect _ alphaX alphaY ((k+1)/2) (k/2) ih
      (levelHorizontal k) (choices k)
    cases hh : levelHorizontal k with
    | false =>
      have hmod : k%2≠1 := by simpa only [levelHorizontal,decide_eq_false_iff_not] using hh
      have hrem := Nat.mod_lt k (by decide : 0 < 2)
      have hdx : (k+1+1)/2=(k+1)/2+1 := by omega
      have hdy : (k+1)/2=k/2 := by omega
      simpa only [levelPath,hh,Bool.false_eq_true,ite_false,hdx,hdy] using hb
    | true =>
      have hmod : k%2=1 := by simpa only [levelHorizontal,decide_eq_true_eq] using hh
      have hdx : (k+1+1)/2=(k+1)/2 := by omega
      have hdy : (k+1)/2=k/2+1 := by omega
      simpa only [levelPath,hh,ite_true,hdx,hdy] using hb

theorem axisDyadic_midpoint_grid (lo hi alpha : ℝ) (depth H : ℕ)
    (h : AxisDyadic lo hi alpha depth) (hH : depth+1 ≤ H) :
    ∃ j : ℤ,(lo+hi)/2=alpha+(8/(2:ℝ)^H)*(j : ℝ) := by
  obtain ⟨a,rfl,rfl⟩ := h
  let j : ℤ := -(2:ℤ)^(H-1)+(2*a+1)*(2:ℤ)^(H-(depth+1))
  have hpow1 : (2:ℝ)^H=(2:ℝ)^(H-1)*2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hpow2 : (2:ℝ)^H=(2:ℝ)^(H-(depth+1))*(2:ℝ)^(depth+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hscale1 : (8/(2:ℝ)^H)*(2:ℝ)^(H-1)=4 := by
    rw [hpow1]
    field_simp <;> norm_num
  have hscale2 : (8/(2:ℝ)^H)*(2:ℝ)^(H-(depth+1))=8/(2:ℝ)^(depth+1) := by
    rw [hpow2]
    field_simp
  refine ⟨j,?_⟩
  rw [axisEndpoint_midpoint]
  change axisEndpoint alpha (depth+1) (2*a+1)=alpha+(8/(2:ℝ)^H)*(j : ℝ)
  dsimp only [axisEndpoint,j]
  push_cast
  calc
    alpha-4+8*(2*(a : ℝ)+1)/(2:ℝ)^(depth+1) =
      alpha-(8/(2:ℝ)^H)*(2:ℝ)^(H-1)+
        (2*(a : ℝ)+1)*((8/(2:ℝ)^H)*(2:ℝ)^(H-(depth+1))) := by
          rw [hscale1,hscale2]
          ring
    _ = _ := by ring

theorem levelPath_midpoint_grid (alphaX alphaY : ℝ) (choices : ℕ→Bool)
    (k H : ℕ) (hk : k < 2*H) :
    ∃ j : ℤ,(levelPath (rootCell alphaX alphaY) choices k).midpoint (levelHorizontal k)=
      (if levelHorizontal k then alphaY else alphaX)+(8/(2:ℝ)^H)*(j : ℝ) := by
  obtain ⟨hx,hy⟩ := levelPath_dyadic alphaX alphaY choices k
  cases hh : levelHorizontal k with
  | false =>
    have hmod : k%2≠1 := by simpa only [levelHorizontal,decide_eq_false_iff_not] using hh
    have hrem := Nat.mod_lt k (by decide : 0 < 2)
    have hdepth : (k+1)/2+1 ≤ H := by omega
    simpa only [Cell.midpoint,hh,Bool.false_eq_true,ite_false] using
      axisDyadic_midpoint_grid _ _ alphaX ((k+1)/2) H hx hdepth
  | true =>
    have hdepth : k/2+1 ≤ H := by omega
    simpa only [Cell.midpoint,hh,ite_true] using
      axisDyadic_midpoint_grid _ _ alphaY (k/2) H hy hdepth
end SchurFormal.SubdivisionValue
