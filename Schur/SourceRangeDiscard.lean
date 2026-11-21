module
public import Schur.SourceRangeGuards
public section
namespace SchurFormal.SubdivisionValue
open RectangularRange
set_option backward.isDefEq.respectTransparency false

theorem source_range_discard (b : ℕ) (hb : 2 ≤ b) {m r : ℕ} (hr : r≤m) (n : ℕ) (hm : 1 ≤ m)
    (C P Pt : Matrix (Fin m) (Fin m) ℂ)
    (O Oh : Matrix (Fin m) (Fin r) ℂ)
    (K V q tau zeta eps t d : ℝ) (hK : 1 ≤ K) (hV : 1 ≤ V)
    (hq0 : 0 ≤ q) (htau0 : 0 ≤ tau) (hzeta0 : 0 ≤ zeta)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (ht : 0 < t) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (heps : eps ≤ t*d/64) (hn : 1 ≤ n)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q)
    (hqsmall : q ≤ 1/4)
    (hP : spectralNorm P ≤ K) (hPt : spectralNorm (Pt-P) ≤ tau)
    (hO : qrRectangularNorm O ≤ V) (hOh : qrRectangularNorm (Oh-O) ≤ (n : ℝ)*zeta)
    (htau : tau ≤ eps/(4*V)) (hzeta : zeta ≤ eps/(16*K*(n : ℝ)))
    (hq : q ≤ eps/(32*K*V))
    (hrank : Module.finrank ℂ (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P).range = r)
    (hY : ∀ x, t * ‖x‖ ≤ ‖rectangularCLM (P*O) x‖)
    (hC : spectralNorm C ≤ 3) (hcomm : C*P=P*C) :
    ∃ Z Z0 : Matrix (Fin m) (Fin m) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      Z0 ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      spectralNorm
        (qrHouseholderQ b (qrPadToSquare hr (roundedRangeProduct b hr Pt Oh))-Z) ≤ q ∧
      spectralNorm (Z0-Z) ≤ 3*d/32 ∧
      RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r)) =
        (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) P).range ∧
      RangeAlignment.lowerLeftMask (fun i => decide (i.val < r)) (Z0.conjTranspose*C*Z0)=0 ∧
      spectralNorm (RangeAlignment.lowerLeftMask
        (fun i => decide (i.val < r)) (Z.conjTranspose*C*Z)) ≤ 9*d/16 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa only [qrPadToSquare_eq_padRight,roundedRangeProduct_append] using
    (RectangularRange.range_formation_discard b hb r s n hm C P Pt O Oh
      K V q tau zeta eps t d hK hV hq0 htau0 hzeta0 heps0 heps1 ht hd hd1 heps hn
      hkernel hqsmall hP hPt hO hOh htau hzeta hq hrank hY hC hcomm)
end SchurFormal.SubdivisionValue
