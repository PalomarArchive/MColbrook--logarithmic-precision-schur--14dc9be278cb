module
public import Schur.SubdivisionAlgorithm
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false
open CellSubdivision

@[expose] noncomputable def levelPath (C : Cell) (choices : ℕ → Bool) : ℕ → Cell
  | 0 => C
  | k+1 => (levelPath C choices k).bisect (levelHorizontal k) (choices k)

theorem levelPath_congr_before (C : Cell) (f g : ℕ → Bool) (k : ℕ)
    (h : ∀ j, j < k → f j=g j) : levelPath C f k=levelPath C g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [levelPath,levelPath,ih (fun j hj => h j (by omega)),h k (by omega)]

theorem levelPath_extend (C : Cell) (choices : ℕ → Bool) (k : ℕ) (lower : Bool) :
    (levelPath C choices k).bisect (levelHorizontal k) lower =
      levelPath C (Function.update choices k lower) (k+1) := by
  rw [levelPath]
  have hc : levelPath C choices k=levelPath C (Function.update choices k lower) k := by
    apply levelPath_congr_before
    intro j hj
    simp only [Function.update_of_ne (by omega : j≠k)]
  rw [← hc]
  simp [Function.update]

theorem levelPath_pairs (C : Cell) (choices : ℕ → Bool) (H : ℕ) :
    levelPath C choices (2*H)=pairPath C choices H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    have hnum : 2*(H+1)=(2*H+1)+1 := by omega
    rw [hnum,levelPath,levelPath,ih,pairPath]
    have hEven : levelHorizontal (2*H)=false := by simp [levelHorizontal,Nat.mul_mod]
    have hOdd : levelHorizontal (2*H+1)=true := by simp [levelHorizontal,Nat.add_mod,Nat.mul_mod]
    rw [hEven,hOdd]

theorem levelPath_surviving_scalar {n m : ℕ}
    (alphaX alphaY : ℝ) (choices : ℕ → Bool) (H : ℕ)
    (lam : Fin n → ℂ) (k : Fin m → Fin n) (hk : Function.Injective k)
    (g : ℝ) (hg : 0<g) (hgap : ∀ i j, i≠j → g≤‖lam i-lam j‖)
    (hcell : ∀ j, (levelPath (rootCell alphaX alphaY) choices (2*H)).contains (lam (k j)))
    (hsize : 8/(2:ℝ)^H≤g/4) : m≤1 := by
  apply surviving_block_scalar alphaX alphaY choices H lam k hk g hg hgap
  · simpa only [levelPath_pairs] using hcell
  · exact hsize
end SchurFormal.SubdivisionValue
