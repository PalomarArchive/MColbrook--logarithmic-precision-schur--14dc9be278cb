module
public import Schur.QRRectangular
public import Schur.MatrixCompression
public import Schur.RangePerturbation
public import Schur.FrameDiscard
public section
open WithLp
open scoped Matrix
namespace SchurFormal.RectangularRange
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def rectangularLinear {m r : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℂ) :
    EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
  (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toLinearMap.comp
    (Y.toLin'.comp (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).toLinearMap)

@[expose] noncomputable def rectangularCLM {m r : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℂ) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (rectangularLinear Y).toContinuousLinearMap

theorem rectangularCLM_apply {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ)
    (x : EuclideanSpace ℂ (Fin r)) :
    rectangularCLM Y x = toLp 2 (Y *ᵥ ofLp x) := rfl

theorem rectangularCLM_column {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ) (j : Fin r) :
    rectangularCLM Y (EigenvectorConstruction.coordinateVector j) = toLp 2 (Y.col j) := by
  ext i
  simp [rectangularCLM_apply, EigenvectorConstruction.coordinateVector]

theorem rectangularCLM_mul {m r k : ℕ} (A : Matrix (Fin m) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin k) ℂ) :
    rectangularCLM (A * B) = (rectangularCLM A).comp (rectangularCLM B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, rectangularCLM_apply]
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

theorem rectangularCLM_add {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℂ) :
    rectangularCLM (A+B) = rectangularCLM A + rectangularCLM B := by
  ext x i
  simp [rectangularCLM_apply, Matrix.add_mulVec]

theorem rectangularCLM_sub {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℂ) :
    rectangularCLM (A-B) = rectangularCLM A - rectangularCLM B := by
  ext x i
  simp [rectangularCLM_apply, Matrix.sub_mulVec]



theorem rectangularNorm_eq_opNorm {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ) :
    qrRectangularNorm Y = ‖rectangularCLM Y‖ := by
  rw [qrRectangularNorm, ← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]
  congr 1
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨toLp 2 x, ?_, ?_⟩
    · simpa only [mem_closedBall_zero_iff, ← euclideanNorm_eq_norm_toLp] using hx
    · change ‖rectangularCLM Y (toLp 2 x)‖ = euclideanNorm (Y *ᵥ x)
      rw [rectangularCLM_apply, ← euclideanNorm_eq_norm_toLp]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨ofLp x, ?_, ?_⟩
    · rw [euclideanNorm_ofLp]
      exact mem_closedBall_zero_iff.mp hx
    · change ‖rectangularCLM Y x‖ = euclideanNorm (Y *ᵥ ofLp x)
      rw [rectangularCLM_apply, ← euclideanNorm_eq_norm_toLp]

theorem rectangularCLM_square {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    rectangularCLM A = Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) A := by
  ext x i
  rfl

theorem rectangular_range_eq_span {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ) :
    (rectangularCLM Y).range =
      Submodule.span ℂ (Set.range (fun j => (toLp 2 (Y.col j) : EuclideanSpace ℂ (Fin m)))) := by
  apply le_antisymm
  · rintro v ⟨x,rfl⟩
    rw [MatrixCompression.euclidean_coordinate_sum x, map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    change x j • rectangularCLM Y (EigenvectorConstruction.coordinateVector j) ∈ _
    rw [rectangularCLM_column]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    exact ⟨EigenvectorConstruction.coordinateVector j, rectangularCLM_column Y j⟩

@[expose] def leadingSquare (r s : ℕ) (R : Matrix (Fin (r+s)) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := fun i j => R (Fin.castAdd s i) j

theorem trapezoidal_factorization (r s : ℕ)
    (Z : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) (R : Matrix (Fin (r+s)) (Fin r) ℂ)
    (htri : ∀ i j, j.val < i.val → R i j = 0) :
    Z * R = qrFirstColumns r s Z * leadingSquare r s R := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add, qrFirstColumns, leadingSquare]
  have hz : ∑ k : Fin s, Z i (Fin.natAdd r k) * R (Fin.natAdd r k) j = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [htri (Fin.natAdd r k) j (by simp only [Fin.val_natAdd]; omega),mul_zero]
  rw [hz,add_zero]

theorem trapezoidal_full_rank_span (r s : ℕ)
    (Z : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) (R : Matrix (Fin (r+s)) (Fin r) ℂ)
    (htri : ∀ i j, j.val < i.val → R i j = 0)
    (hinj : Function.Injective (rectangularCLM (Z*R))) :
    Function.Bijective (rectangularCLM (leadingSquare r s R)) ∧
    (rectangularCLM (Z*R)).range =
      Submodule.span ℂ (Set.range (fun j : Fin r => qrColumn Z (Fin.castAdd s j))) := by
  have hf := trapezoidal_factorization r s Z R htri
  have hm : rectangularCLM (Z*R) =
      (rectangularCLM (qrFirstColumns r s Z)).comp (rectangularCLM (leadingSquare r s R)) := by
    rw [hf, rectangularCLM_mul]
  have hi : Function.Injective (rectangularCLM (leadingSquare r s R)) := by
    intro x y hxy
    apply hinj
    rw [hm]
    exact congrArg (rectangularCLM (qrFirstColumns r s Z)) hxy
  have hs : Function.Surjective (rectangularCLM (leadingSquare r s R)) :=
    LinearMap.surjective_of_injective (f := (rectangularCLM (leadingSquare r s R)).toLinearMap) hi
  refine ⟨⟨hi,hs⟩, ?_⟩
  have hrange : (rectangularCLM (Z*R)).range =
      (rectangularCLM (qrFirstColumns r s Z)).range := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨rectangularCLM (leadingSquare r s R) x, by rw [hm]; rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := hs x
      refine ⟨y,?_⟩
      rw [hm]
      change rectangularCLM (qrFirstColumns r s Z) (rectangularCLM (leadingSquare r s R) y) = _
      rw [hy]
      rfl
  rw [hrange, rectangular_range_eq_span]
  rfl



theorem rectangularNorm_nonneg {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ) :
    0 ≤ qrRectangularNorm Y := by
  rw [rectangularNorm_eq_opNorm]
  exact norm_nonneg _

theorem rectangularNorm_add_le {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℂ) :
    qrRectangularNorm (A+B) ≤ qrRectangularNorm A + qrRectangularNorm B := by
  simp only [rectangularNorm_eq_opNorm, rectangularCLM_add]
  exact norm_add_le _ _

theorem rectangularNorm_mul_le {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin r) ℂ) :
    qrRectangularNorm (A*B) ≤ spectralNorm A * qrRectangularNorm B := by
  simp only [rectangularNorm_eq_opNorm, rectangularCLM_mul, ← rectangularCLM_square,
    spectralNorm_eq_opNorm]
  rw [rectangularCLM_square]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem full_rank_qr_range (b : ℕ) (hb : 2 ≤ b) (r s : ℕ) (hm : 1 ≤ r+s)
    (Y A : Matrix (Fin (r+s)) (Fin r) ℂ) (q eps t : ℝ)
    (hq : (2 : ℝ)^20 * ((r+s : ℕ) : ℝ)^6 * roundingUnit b ≤ q)
    (hqsmall : q ≤ 1/4) (heps : 0 ≤ eps) (hepst : eps < t)
    (hY : ∀ x, t * ‖x‖ ≤ ‖rectangularCLM Y x‖)
    (htotal : qrRectangularNorm (A-Y) + q * qrRectangularNorm A ≤ eps) :
    ∃ Z : Matrix (Fin (r+s)) (Fin (r+s)) ℂ,
    ∃ E : Matrix (Fin (r+s)) (Fin r) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ ∧
      Y+E = Z * qrFirstColumns r s (qrHouseholderR b (qrPadRight s A)) ∧
      spectralNorm (qrHouseholderQ b (qrPadRight s A)-Z) ≤ q ∧
      qrRectangularNorm E ≤ eps ∧
      Function.Bijective (rectangularCLM
        (leadingSquare r s (qrFirstColumns r s (qrHouseholderR b (qrPadRight s A))))) ∧
      (rectangularCLM (Y+E)).range =
        Submodule.span ℂ (Set.range (fun j : Fin r => qrColumn Z (Fin.castAdd s j))) := by
  have hk := hq.trans hqsmall
  obtain ⟨Z,D,hZ,hfactor,hQ,hD,htri⟩ := qrRectangular_kernel_C0_append b hb r s hm A hk
  let E := (A-Y)+D
  have heq : Y+E = A+D := by dsimp [E]; abel
  have hEn : qrRectangularNorm E ≤ eps := by
    have hD' : qrRectangularNorm D ≤ q * qrRectangularNorm A :=
      hD.trans (mul_le_mul_of_nonneg_right hq (rectangularNorm_nonneg A))
    exact (rectangularNorm_add_le (A-Y) D).trans (by linarith)
  have hinj : Function.Injective (rectangularCLM (Y+E)) := by
    rw [rectangularCLM_add]
    exact perturbedMap_injective (rectangularCLM Y) (rectangularCLM E)
      t eps hepst hY (by rw [← rectangularNorm_eq_opNorm]; exact hEn)
  have hi : Function.Injective
      (rectangularCLM (Z * qrFirstColumns r s (qrHouseholderR b (qrPadRight s A)))) := by
    rw [← hfactor, ← heq]
    exact hinj
  obtain ⟨hbij,hspan⟩ := trapezoidal_full_rank_span r s Z
    (qrFirstColumns r s (qrHouseholderR b (qrPadRight s A))) htri hi
  refine ⟨Z,E,hZ,heq.trans hfactor,hQ.trans hq,hEn,hbij,?_⟩
  rw [heq,hfactor]
  exact hspan




theorem rectangular_range_finrank {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ)
    (hY : Function.Injective (rectangularCLM Y)) :
    Module.finrank ℂ (rectangularCLM Y).range = r := by
  rw [LinearMap.finrank_range_of_inj (f := (rectangularCLM Y).toLinearMap) hY]
  rw [(WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).finrank_eq]
  simp

theorem rectangular_lower_injective {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℂ)
    (t : ℝ) (ht : 0 < t) (hY : ∀ x, t * ‖x‖ ≤ ‖rectangularCLM Y x‖) :
    Function.Injective (rectangularCLM Y) := by
  intro x y hxy
  have h := hY (x-y)
  rw [map_sub,hxy,sub_self,norm_zero] at h
  have hn : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem projector_product_range {m r : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ) (O : Matrix (Fin m) (Fin r) ℂ)
    (hr : Module.finrank ℂ (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P).range = r)
    (hY : Function.Injective (rectangularCLM (P*O))) :
    (rectangularCLM (P*O)).range =
      (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P).range := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨x,rfl⟩
    refine ⟨rectangularCLM O x, ?_⟩
    rw [rectangularCLM_mul, rectangularCLM_square]
    rfl
  · rw [rectangular_range_finrank (P*O) hY,hr]

end SchurFormal.RectangularRange
