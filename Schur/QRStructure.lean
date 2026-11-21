module

public import Schur.QRLeftStep
public import Mathlib.Tactic

/-! The structural QR invariant. A zero active column is permitted. The
exact reflector and the computed update use the same current active column. -/

public section

namespace SchurFormal

open WithLp
open scoped Matrix

@[expose] noncomputable def qrTailPart {n : ℕ} (k : Fin n)
    (y : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => if k.val ≤ i.val then y i else 0)

theorem householderUnitVector_coord_zero {n : ℕ} (k i : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) (hi : i ≠ k) (hx : x i = 0) :
    householderUnitVector (PiLp.single 2 k (1 : ℂ)) x i = 0 := by
  simp [householderUnitVector, householderVector, hi, hx]

theorem qrTail_normal_above_zero {n : ℕ} (k i : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) (hi : i.val < k.val) :
    householderUnitVector (PiLp.single 2 k (1 : ℂ)) (qrTailPart k x) i = 0 := by
  apply householderUnitVector_coord_zero k i
  · intro h; subst i; omega
  · have hki : ¬ k ≤ i := by omega
    simp [qrTailPart, hki]

theorem qrInner_disjoint_support {n : ℕ} (v y : EuclideanSpace ℂ (Fin n))
    (h : ∀ i, v i = 0 ∨ y i = 0) : inner ℂ v y = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_eq_zero
  intro i hi
  rcases h i with hv | hy
  · simp [hv]
  · simp [hy]

theorem qrTail_reflector_fixes_prefix {n : ℕ} (k : Fin n)
    (x y : EuclideanSpace ℂ (Fin n)) (hy : ∀ i, k.val ≤ i.val → y i = 0) :
    exactHouseholder
      (householderUnitVector (PiLp.single 2 k (1 : ℂ)) (qrTailPart k x)) y = y := by
  apply exactHouseholder_fixes_perpendicular
  apply qrInner_disjoint_support
  intro i
  by_cases hi : k.val ≤ i.val
  · exact Or.inr (hy i hi)
  · exact Or.inl (qrTail_normal_above_zero k i x (Nat.lt_of_not_ge hi))

theorem qrTail_reflector_column_below_zero {n : ℕ} (k i : Fin n)
    (y : EuclideanSpace ℂ (Fin n)) (hi : k.val < i.val) :
    exactHouseholder
      (householderUnitVector (PiLp.single 2 k (1 : ℂ)) (qrTailPart k y)) y i = 0 := by
  let v := householderUnitVector (PiLp.single 2 k (1 : ℂ)) (qrTailPart k y)
  have hfix : exactHouseholder v (y - qrTailPart k y) = y - qrTailPart k y := by
    apply qrTail_reflector_fixes_prefix k y
    intro j hj
    have hkj : k ≤ j := hj
    simp [qrTailPart, hkj]
  have hactive := householderUnitVector_activeColumn_all
    (PiLp.single 2 k (1 : ℂ)) (qrTailPart k y) (by simp)
  have hdecomp : y = qrTailPart k y + (y - qrTailPart k y) := by module
  have h := congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i)
    ((congrArg (exactHouseholder v) hdecomp).trans
      ((exactHouseholder v).map_add _ _))
  rw [hfix] at h
  change (exactHouseholder v) y i =
    ((exactHouseholder v) (qrTailPart k y)) i + (y - qrTailPart k y) i at h
  have hki : i ≠ k := by intro he; subst i; omega
  have hz : (exactHouseholder v) (qrTailPart k y) i = 0 := by
    have hc := congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i) hactive
    simpa [v, hki] using hc
  rw [hz] at h
  have hki : k ≤ i := hi.le
  simpa [v, qrTailPart, hki] using h

@[expose] def qrTriangularThrough {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) : Prop :=
  ∀ i j, j.val < t → j.val < i.val → R i j = 0

@[expose] noncomputable def qrLowerMask {n : ℕ} (t : ℕ)
    (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j.val < t ∧ j.val < i.val then 0 else R i j

theorem qrLowerMask_triangularThrough {n : ℕ} (t : ℕ)
    (R : Matrix (Fin n) (Fin n) ℂ) : qrTriangularThrough (qrLowerMask t R) t := by
  intro i j hj hij
  simp [qrLowerMask, hj, hij]

theorem qrTriangularThrough_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    qrTriangularThrough R 0 := by
  intro i j hj
  omega

theorem qrExactStep_triangularThrough {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : qrTriangularThrough R k.val) :
    qrTriangularThrough
      (householderMatrix (householderUnitVector (PiLp.single 2 k (1 : ℂ))
        (qrTailPart k (qrColumn R k))) * R) (k.val + 1) := by
  intro i j hj hij
  have hcol := qrColumn_householder_mul
    (householderUnitVector (PiLp.single 2 k (1 : ℂ)) (qrTailPart k (qrColumn R k))) R j
  have hc := congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i) hcol
  change (householderMatrix (householderUnitVector (PiLp.single 2 k (1 : ℂ))
    (qrTailPart k (qrColumn R k))) * R) i j = _ at hc
  rw [hc]
  by_cases hjk : j.val < k.val
  · have hfix := qrTail_reflector_fixes_prefix k (qrColumn R k) (qrColumn R j) (by
      intro a ha
      exact hR a j hjk (by omega))
    rw [hfix]
    exact hR i j hjk hij
  · have heq : j = k := Fin.ext (by omega)
    subst j
    exact qrTail_reflector_column_below_zero k i (qrColumn R k) hij

end SchurFormal
