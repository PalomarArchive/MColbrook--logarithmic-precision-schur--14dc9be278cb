module
public import Schur.RectangularRange
public import Schur.MatrixMultiplication
public section
open WithLp
open scoped Matrix
namespace SchurFormal.RectangularRange
set_option backward.isDefEq.respectTransparency false

/-- The classical product kernel with zero-padded unused columns. -/
@[expose] noncomputable def roundedRectangularMul (b r s : ℕ)
    (P : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (O : Matrix (Fin (r+s)) (Fin r) ℂ) : Matrix (Fin (r+s)) (Fin r) ℂ :=
  qrFirstColumns r s (roundedMatrixMul b P (qrPadRight s O))

theorem roundedRectangularMul_error (b : ℕ) (hb : 2 ≤ b) (r s : ℕ) (hm : 1 ≤ r+s)
    (P : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) (O : Matrix (Fin (r+s)) (Fin r) ℂ)
    (q : ℝ) (hq : (2 : ℝ)^20 * ((r+s : ℕ) : ℝ)^6 * roundingUnit b ≤ q)
    (hqsmall : q ≤ 1/4) :
    qrRectangularNorm (roundedRectangularMul b r s P O - P*O) ≤
      q * spectralNorm P * qrRectangularNorm O := by
  have h := matrixMultiplicationKernelBound hm b hb P (qrPadRight s O) (hq.trans hqsmall)
  have hf : qrFirstColumns r s (roundedMatrixMul b P (qrPadRight s O) - P * qrPadRight s O) =
      roundedRectangularMul b r s P O - P*O := by
    rw [qrFirstColumns_sub,qrFirstColumns_mul,qrFirstColumns_pad]
    rfl
  have ht := qrFirstColumns_norm_le r s
    (roundedMatrixMul b P (qrPadRight s O) - P * qrPadRight s O)
  rw [hf] at ht
  have hcoef := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (spectralNorm_nonneg P)) (rectangularNorm_nonneg O)
  rw [qrPadRight_norm] at h
  exact ht.trans (h.trans hcoef)

theorem range_formation_budgets (b : ℕ) (hb : 2 ≤ b) (r s n : ℕ) (hm : 1 ≤ r+s)
    (P Pt : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (O Oh : Matrix (Fin (r+s)) (Fin r) ℂ)
    (K V q tau zeta eps : ℝ) (hK : 1 ≤ K) (hV : 1 ≤ V)
    (hq0 : 0 ≤ q) (htau0 : 0 ≤ tau) (hzeta0 : 0 ≤ zeta)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hn : 1 ≤ n)
    (hkernel : (2 : ℝ)^20 * ((r+s : ℕ) : ℝ)^6 * roundingUnit b ≤ q)
    (hqsmall : q ≤ 1/4)
    (hP : spectralNorm P ≤ K) (hPt : spectralNorm (Pt-P) ≤ tau)
    (hO : qrRectangularNorm O ≤ V) (hOh : qrRectangularNorm (Oh-O) ≤ (n : ℝ)*zeta)
    (htau : tau ≤ eps/(4*V)) (hzeta : zeta ≤ eps/(16*K*(n : ℝ)))
    (hq : q ≤ eps/(32*K*V)) :
    qrRectangularNorm (roundedRectangularMul b r s Pt Oh - P*O) ≤ eps/2 ∧
    qrRectangularNorm (roundedRectangularMul b r s Pt Oh) ≤ 2*K*V ∧
    qrRectangularNorm (roundedRectangularMul b r s Pt Oh - P*O) +
      q * qrRectangularNorm (roundedRectangularMul b r s Pt Oh) ≤ eps := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKV : 1 ≤ K*V := by nlinarith
  have htV : tau*V ≤ eps/4 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 4*V)).mp htau
    nlinarith
  have hzKn : K*(n : ℝ)*zeta ≤ eps/16 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 16*K*(n : ℝ))).mp hzeta
    nlinarith
  have hqKV : q*K*V ≤ eps/32 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 32*K*V)).mp hq
    nlinarith
  have ht1 : tau ≤ 1 := by nlinarith [mul_nonneg htau0 (sub_nonneg.mpr hV)]
  have hnz0 : 0 ≤ (n : ℝ)*zeta := mul_nonneg (Nat.cast_nonneg _) hzeta0
  have hnz1 : (n : ℝ)*zeta ≤ 1 := by
    have ht := mul_nonneg hnz0 (sub_nonneg.mpr hK)
    nlinarith
  have hPtN : spectralNorm Pt ≤ 2*K := by
    have ht := spectralNorm_add_le (Pt-P) P
    have he : Pt-P+P=Pt := by abel
    rw [he] at ht
    linarith
  have hOhN : qrRectangularNorm Oh ≤ 2*V := by
    have ht := rectangularNorm_add_le (Oh-O) O
    have he : Oh-O+O=Oh := by abel
    rw [he] at ht
    linarith
  have hPt0 := spectralNorm_nonneg Pt
  have hOh0 := rectangularNorm_nonneg Oh
  have hprod : qrRectangularNorm
      (roundedRectangularMul b r s Pt Oh - Pt*Oh) ≤ eps/8 := by
    have ht := roundedRectangularMul_error b hb r s hm Pt Oh q hkernel hqsmall
    have hbound : q*spectralNorm Pt*qrRectangularNorm Oh ≤ 4*(q*K*V) := by
      calc
        _ ≤ q*(2*K)*(2*V) := by gcongr
        _ = _ := by ring
    linarith
  have hproj : qrRectangularNorm ((Pt-P)*O) ≤ eps/4 := by
    have ht := rectangularNorm_mul_le (Pt-P) O
    have hbnd : spectralNorm (Pt-P)*qrRectangularNorm O ≤ tau*V := by
      exact mul_le_mul hPt hO (rectangularNorm_nonneg O) htau0
    linarith
  have hsample : qrRectangularNorm (Pt*(Oh-O)) ≤ eps/8 := by
    have ht := rectangularNorm_mul_le Pt (Oh-O)
    have hbnd : spectralNorm Pt*qrRectangularNorm (Oh-O) ≤ 2*K*((n : ℝ)*zeta) := by
      exact mul_le_mul hPtN hOh (rectangularNorm_nonneg (Oh-O)) (by linarith)
    nlinarith
  have heq : roundedRectangularMul b r s Pt Oh - P*O =
      (roundedRectangularMul b r s Pt Oh - Pt*Oh) + (Pt-P)*O + Pt*(Oh-O) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    abel
  have herr : qrRectangularNorm (roundedRectangularMul b r s Pt Oh - P*O) ≤ eps/2 := by
    rw [heq]
    have ht := rectangularNorm_add_le
      (roundedRectangularMul b r s Pt Oh - Pt*Oh + (Pt-P)*O) (Pt*(Oh-O))
    have ht' := rectangularNorm_add_le
      (roundedRectangularMul b r s Pt Oh - Pt*Oh) ((Pt-P)*O)
    linarith
  have hAN : qrRectangularNorm (roundedRectangularMul b r s Pt Oh) ≤ 2*K*V := by
    have hY := (rectangularNorm_mul_le P O).trans
      (mul_le_mul hP hO (rectangularNorm_nonneg O) (by linarith))
    have ht := rectangularNorm_add_le (roundedRectangularMul b r s Pt Oh - P*O) (P*O)
    have he : roundedRectangularMul b r s Pt Oh - P*O + P*O =
      roundedRectangularMul b r s Pt Oh := by abel
    rw [he] at ht
    linarith
  refine ⟨herr,hAN,?_⟩
  have ht := mul_le_mul_of_nonneg_left hAN hq0
  nlinarith


theorem selectedFrameSpace_prefix (r s : ℕ)
    (Z : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) :
    RangeAlignment.selectedFrameSpace Z (fun i => decide (i.val < r)) =
      Submodule.span ℂ (Set.range (fun j : Fin r => qrColumn Z (Fin.castAdd s j))) := by
  unfold RangeAlignment.selectedFrameSpace
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨⟨i.val.val,of_decide_eq_true i.property⟩,?_⟩
    rfl
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Fin.castAdd s i,by simp⟩,rfl⟩

theorem range_formation_qr (b : ℕ) (hb : 2 ≤ b) (r s n : ℕ) (hm : 1 ≤ r+s)
    (P Pt : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (O Oh : Matrix (Fin (r+s)) (Fin r) ℂ)
    (K V q tau zeta eps t d : ℝ) (hK : 1 ≤ K) (hV : 1 ≤ V)
    (hq0 : 0 ≤ q) (htau0 : 0 ≤ tau) (hzeta0 : 0 ≤ zeta)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (ht : 0 < t) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (heps : eps ≤ t*d/64) (hn : 1 ≤ n)
    (hkernel : (2 : ℝ)^20 * ((r+s : ℕ) : ℝ)^6 * roundingUnit b ≤ q)
    (hqsmall : q ≤ 1/4)
    (hP : spectralNorm P ≤ K) (hPt : spectralNorm (Pt-P) ≤ tau)
    (hO : qrRectangularNorm O ≤ V) (hOh : qrRectangularNorm (Oh-O) ≤ (n : ℝ)*zeta)
    (htau : tau ≤ eps/(4*V)) (hzeta : zeta ≤ eps/(16*K*(n : ℝ)))
    (hq : q ≤ eps/(32*K*V))
    (hrank : Module.finrank ℂ (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range = r)
    (hY : ∀ x, t * ‖x‖ ≤ ‖rectangularCLM (P*O) x‖) :
    ∃ Z : Matrix (Fin (r+s)) (Fin (r+s)) ℂ,
    ∃ E : Matrix (Fin (r+s)) (Fin r) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ ∧
      P*O+E = Z * qrFirstColumns r s
        (qrHouseholderR b (qrPadRight s (roundedRectangularMul b r s Pt Oh))) ∧
      spectralNorm
        (qrHouseholderQ b (qrPadRight s (roundedRectangularMul b r s Pt Oh))-Z) ≤ q ∧
      qrRectangularNorm E ≤ eps ∧
      RangeAlignment.selectedFrameSpace Z (fun i => decide (i.val < r)) =
        (rectangularCLM (P*O+E)).range ∧
      Module.finrank ℂ (RangeAlignment.selectedFrameSpace Z (fun i => decide (i.val < r))) = r ∧
      (∀ x ∈ RangeAlignment.selectedFrameSpace Z (fun i => decide (i.val < r)),
        ‖(Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).rangeᗮ.starProjection x‖ ≤ d/32*‖x‖) := by
  have hbud := range_formation_budgets b hb r s n hm P Pt O Oh K V q tau zeta eps
    hK hV hq0 htau0 hzeta0 heps0 heps1 hn hkernel hqsmall hP hPt hO hOh htau hzeta hq
  have hepst := (rangeAngle_budget t d eps ht hd hd1 heps0 heps).1
  obtain ⟨Z,E,hZ,hf,hQ,hEn,hbij,hspan⟩ :=
    full_rank_qr_range b hb r s hm (P*O) (roundedRectangularMul b r s Pt Oh) q eps t
      hkernel hqsmall heps0 (by linarith) hY hbud.2.2
  have hnE : ‖rectangularCLM E‖ ≤ eps := by
    rw [← rectangularNorm_eq_opNorm]
    exact hEn
  have hpert := rangeExtraction_projection_bound (rectangularCLM (P*O)) (rectangularCLM E)
    t d eps ht hd hd1 heps0 heps hY hnE
  have hi : Function.Injective (rectangularCLM (P*O+E)) := by
    rw [rectangularCLM_add]
    exact hpert.1
  have hspace : RangeAlignment.selectedFrameSpace Z (fun i => decide (i.val < r)) =
      (rectangularCLM (P*O+E)).range := by
    rw [selectedFrameSpace_prefix]
    exact hspan.symm
  have hideal : (rectangularCLM (P*O)).range =
      (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range :=
    projector_product_range P O hrank (rectangular_lower_injective (P*O) t ht hY)
  refine ⟨Z,E,hZ,hf,hQ,hEn,hspace,?_,?_⟩
  · rw [hspace]
    exact rectangular_range_finrank (P*O+E) hi
  · intro x hx
    rw [hspace,rectangularCLM_add] at hx
    have h := hpert.2 x hx
    simpa only [hideal] using h

theorem range_formation_discard (b : ℕ) (hb : 2 ≤ b) (r s n : ℕ) (hm : 1 ≤ r+s)
    (C P Pt : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (O Oh : Matrix (Fin (r+s)) (Fin r) ℂ)
    (K V q tau zeta eps t d : ℝ) (hK : 1 ≤ K) (hV : 1 ≤ V)
    (hq0 : 0 ≤ q) (htau0 : 0 ≤ tau) (hzeta0 : 0 ≤ zeta)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (ht : 0 < t) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (heps : eps ≤ t*d/64) (hn : 1 ≤ n)
    (hkernel : (2 : ℝ)^20 * ((r+s : ℕ) : ℝ)^6 * roundingUnit b ≤ q)
    (hqsmall : q ≤ 1/4)
    (hP : spectralNorm P ≤ K) (hPt : spectralNorm (Pt-P) ≤ tau)
    (hO : qrRectangularNorm O ≤ V) (hOh : qrRectangularNorm (Oh-O) ≤ (n : ℝ)*zeta)
    (htau : tau ≤ eps/(4*V)) (hzeta : zeta ≤ eps/(16*K*(n : ℝ)))
    (hq : q ≤ eps/(32*K*V))
    (hrank : Module.finrank ℂ (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range = r)
    (hY : ∀ x, t * ‖x‖ ≤ ‖rectangularCLM (P*O) x‖)
    (hC : spectralNorm C ≤ 3) (hcomm : C*P=P*C) :
    ∃ Z Z0 : Matrix (Fin (r+s)) (Fin (r+s)) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ ∧
      Z0 ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ ∧
      spectralNorm
        (qrHouseholderQ b (qrPadRight s (roundedRectangularMul b r s Pt Oh))-Z) ≤ q ∧
      spectralNorm (Z0-Z) ≤ 3*d/32 ∧
      RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r)) =
        (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range ∧
      RangeAlignment.lowerLeftMask (fun i => decide (i.val < r)) (Z0.conjTranspose*C*Z0)=0 ∧
      spectralNorm (RangeAlignment.lowerLeftMask
        (fun i => decide (i.val < r)) (Z.conjTranspose*C*Z)) ≤ 9*d/16 := by
  obtain ⟨Z,E,hZ,hf,hQ,hEn,hspace,hdim,hgap⟩ := range_formation_qr b hb r s n hm
    P Pt O Oh K V q tau zeta eps t d hK hV hq0 htau0 hzeta0 heps0 heps1 ht hd hd1 heps hn
    hkernel hqsmall hP hPt hO hOh htau hzeta hq hrank hY
  have hinv : ∀ x ∈ (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range,
      Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) C x ∈
        (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range := by
    rintro x ⟨v,rfl⟩
    refine ⟨Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) C v,?_⟩
    have h := congrArg (fun A : Matrix (Fin (r+s)) (Fin (r+s)) ℂ =>
      Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) A v) hcomm
    change Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P
      (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) C v) =
      Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) C
        (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P v)
    simpa only [map_mul,mul_apply_eq_comp] using h.symm
  obtain ⟨Z0,hZ0,hclose,hspan,hzero,hdiscard⟩ := RangeAlignment.range_angle_discard_bound
    (by omega : 0 < r+s) C Z hZ (fun i => decide (i.val < r))
    (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ) P).range
    (hrank.trans hdim.symm) hC d hd hd1 hgap hinv
  exact ⟨Z,Z0,hZ,hZ0,hQ,hclose,hspan,hzero,hdiscard⟩

end SchurFormal.RectangularRange
