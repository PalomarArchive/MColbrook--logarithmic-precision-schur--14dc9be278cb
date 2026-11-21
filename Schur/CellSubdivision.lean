module
public import Schur.GlobalSpectralInvariant
public section
noncomputable section
namespace SchurFormal.CellSubdivision
set_option backward.isDefEq.respectTransparency false

structure Cell where
  lowerX : ℝ
  upperX : ℝ
  lowerY : ℝ
  upperY : ℝ
  deriving DecidableEq

@[expose] def Cell.contains (C : Cell) (z : ℂ) : Prop :=
  C.lowerX ≤ z.re ∧ z.re ≤ C.upperX ∧ C.lowerY ≤ z.im ∧ z.im ≤ C.upperY
@[expose] def Cell.widthX (C : Cell) := C.upperX-C.lowerX
@[expose] def Cell.widthY (C : Cell) := C.upperY-C.lowerY
@[expose] def Cell.midpoint (C : Cell) (horizontal : Bool) : ℝ :=
  if horizontal then (C.lowerY+C.upperY)/2 else (C.lowerX+C.upperX)/2

@[expose] def Cell.bisect (C : Cell) (horizontal lower : Bool) : Cell :=
  if horizontal then
    if lower then ⟨C.lowerX,C.upperX,C.lowerY,C.midpoint true⟩
      else ⟨C.lowerX,C.upperX,C.midpoint true,C.upperY⟩
  else
    if lower then ⟨C.lowerX,C.midpoint false,C.lowerY,C.upperY⟩
      else ⟨C.midpoint false,C.upperX,C.lowerY,C.upperY⟩

theorem bisect_contains (C : Cell) (horizontal lower : Bool) (z : ℂ)
    (hz : C.contains z)
    (hside : if lower then
      (if horizontal then z.im else z.re) ≤ C.midpoint horizontal
      else C.midpoint horizontal ≤ (if horizontal then z.im else z.re)) :
    (C.bisect horizontal lower).contains z := by
  rcases hz with ⟨hx0,hx1,hy0,hy1⟩
  cases horizontal <;> cases lower <;>
    simp only [Cell.bisect,Cell.contains,Cell.midpoint,Bool.false_eq_true,ite_false,ite_true] at hside ⊢ <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem bisect_widthX (C : Cell) (horizontal lower : Bool) :
    (C.bisect horizontal lower).widthX =
      if horizontal then C.widthX else C.widthX/2 := by
  cases horizontal <;> cases lower <;> simp [Cell.bisect,Cell.midpoint,Cell.widthX] <;> ring

theorem bisect_widthY (C : Cell) (horizontal lower : Bool) :
    (C.bisect horizontal lower).widthY =
      if horizontal then C.widthY/2 else C.widthY := by
  cases horizontal <;> cases lower <;> simp [Cell.bisect,Cell.midpoint,Cell.widthY] <;> ring

@[expose] def rootCell (alphaX alphaY : ℝ) : Cell :=
  ⟨alphaX-4,alphaX+4,alphaY-4,alphaY+4⟩

@[expose] def pairPath (C : Cell) (choices : ℕ → Bool) : ℕ → Cell
  | 0 => C
  | k+1 => ((pairPath C choices k).bisect false (choices (2*k))).bisect true (choices (2*k+1))

theorem pairPath_widthX (C : Cell) (choices : ℕ → Bool) (H : ℕ) :
    (pairPath C choices H).widthX=C.widthX/(2:ℝ)^H := by
  induction H with
  | zero => simp [pairPath]
  | succ H ih =>
    rw [pairPath,bisect_widthX,bisect_widthX]
    simp only [Bool.false_eq_true,ite_true,ite_false,ih,pow_succ]
    ring

theorem pairPath_widthY (C : Cell) (choices : ℕ → Bool) (H : ℕ) :
    (pairPath C choices H).widthY=C.widthY/(2:ℝ)^H := by
  induction H with
  | zero => simp [pairPath]
  | succ H ih =>
    rw [pairPath,bisect_widthY,bisect_widthY]
    simp only [Bool.false_eq_true,ite_true,ite_false,ih,pow_succ]
    ring

theorem small_cell_norm_difference (C : Cell) (x y : ℂ) (g : ℝ) (hg : 0 < g)
    (hx : C.contains x) (hy : C.contains y)
    (hX : C.widthX ≤ g/4) (hY : C.widthY ≤ g/4) : ‖x-y‖ < g := by
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  have hre0 : -g/4 ≤ (x-y).re := by simp only [Complex.sub_re]; dsimp [Cell.widthX] at hX; linarith
  have hre1 : (x-y).re ≤ g/4 := by simp only [Complex.sub_re]; dsimp [Cell.widthX] at hX; linarith
  have him0 : -g/4 ≤ (x-y).im := by simp only [Complex.sub_im]; dsimp [Cell.widthY] at hY; linarith
  have him1 : (x-y).im ≤ g/4 := by simp only [Complex.sub_im]; dsimp [Cell.widthY] at hY; linarith
  have hre := mul_nonneg (sub_nonneg.mpr hre1) (sub_nonneg.mpr hre0)
  have him := mul_nonneg (sub_nonneg.mpr him1) (sub_nonneg.mpr him0)
  have hnorm := Complex.sq_norm (x-y)
  change ‖x-y‖^2=(x-y).re*(x-y).re+(x-y).im*(x-y).im at hnorm
  nlinarith [norm_nonneg (x-y)]

theorem small_cell_order_le_one {n m : ℕ} (C : Cell)
    (lam : Fin n → ℂ) (k : Fin m → Fin n) (hk : Function.Injective k)
    (g : ℝ) (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i-lam j‖)
    (hcell : ∀ j, C.contains (lam (k j)))
    (hX : C.widthX ≤ g/4) (hY : C.widthY ≤ g/4) : m ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ m := by omega
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; dsimp [i,j] at hv; omega
  have hgap' := hgap (k i) (k j) (fun h => hij (hk h))
  have hclose := small_cell_norm_difference C (lam (k i)) (lam (k j)) g hg (hcell i) (hcell j) hX hY
  linarith

theorem surviving_block_scalar {n m : ℕ} (alphaX alphaY : ℝ) (choices : ℕ → Bool) (H : ℕ)
    (lam : Fin n → ℂ) (k : Fin m → Fin n) (hk : Function.Injective k)
    (g : ℝ) (hg : 0 < g) (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i-lam j‖)
    (hcell : ∀ j, (pairPath (rootCell alphaX alphaY) choices H).contains (lam (k j)))
    (hsize : 8/(2:ℝ)^H ≤ g/4) : m ≤ 1 := by
  apply small_cell_order_le_one _ lam k hk g hg hgap hcell
  · rw [pairPath_widthX]
    convert hsize using 1 <;> norm_num [rootCell,Cell.widthX]
  · rw [pairPath_widthY]
    convert hsize using 1 <;> norm_num [rootCell,Cell.widthY]
end SchurFormal.CellSubdivision
