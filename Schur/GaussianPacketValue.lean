module
public import Schur.GaussianRangeCoupling
public import Schur.RangePacketCouplingValue
public section
namespace SchurFormal.SubdivisionValue
open RectangularRange
open WithLp
set_option backward.isDefEq.respectTransparency false

@[expose] def columnMatrix {m r : ℕ} (cols : Fin r→EuclideanSpace ℂ (Fin m)) :
    Matrix (Fin m) (Fin r) ℂ := fun i j => (cols j).ofLp i

theorem columnMatrix_action {m r : ℕ} (cols : Fin r→EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℂ (Fin r)) :
    rectangularCLM (columnMatrix cols) x=∑ j : Fin r,x.ofLp j • cols j := by
  ext i
  rw [rectangularCLM_apply,MatrixCompression.euclidean_sum_apply]
  simp [columnMatrix,Matrix.mulVec,dotProduct,PiLp.smul_apply,mul_comm]

theorem projected_columnMatrix_action {m r : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ) (cols : Fin r→EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℂ (Fin r)) :
    rectangularCLM (P*columnMatrix cols) x=
      ∑ j : Fin r,x.ofLp j • Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P (cols j) := by
  rw [rectangularCLM_mul,rectangularCLM_square]
  simp only [ContinuousLinearMap.comp_apply,columnMatrix_action,map_sum,map_smul]

theorem unit_lower_to_all {m r : ℕ}
    (A : EuclideanSpace ℂ (Fin r)→L[ℂ] EuclideanSpace ℂ (Fin m))
    (t : ℝ) (h : ∀ v,‖v‖=1 → t ≤ ‖A v‖) :
    ∀ x,t*‖x‖ ≤ ‖A x‖ := by
  intro x
  by_cases hx : x=0
  · simp [hx]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : EuclideanSpace ℂ (Fin r) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hv : ‖v‖=1 := by
    rw [show v=((‖x‖⁻¹ : ℝ) : ℂ) • x by rfl,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx),inv_mul_cancel₀ hnx.ne']
  have hh := h v hv
  rw [show v=((‖x‖⁻¹ : ℝ) : ℂ) • x by rfl,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx)] at hh
  calc
    t*‖x‖ ≤ (‖x‖⁻¹*‖A x‖)*‖x‖ := mul_le_mul_of_nonneg_right hh hnx.le
    _ = ‖A x‖ := by field_simp

theorem rangeWitness_columnMatrix_lower {m r b J ell width : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ) (zeta t : ℝ)
    (bits : FairBitTape ((m*r)*(width+width)))
    (hw : Gaussian.RangeSampleWitness m r b J ell width
      (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P) zeta t bits) :
    ∃ cols : Fin r→EuclideanSpace ℂ (Fin m),
      (∀ k : Fin (m*r),∃ z,sampleGaussianArray (m*r) b J ell width bits k=some z ∧
        ‖z-Gaussian.columnEntryArrayEquiv m r cols k‖ ≤ zeta) ∧
      (∀ i j,‖(cols j).ofLp i‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ∧
      ∀ x,t*‖x‖ ≤ ‖rectangularCLM (P*columnMatrix cols) x‖ := by
  obtain ⟨cols,hs,he,hl⟩ := Gaussian.rangeSampleWitness_unit_lower _ _ _ _ hw
  refine ⟨cols,hs,he,unit_lower_to_all _ t ?_⟩
  intro v hv
  rw [projected_columnMatrix_action]
  exact hl v hv
end SchurFormal.SubdivisionValue
