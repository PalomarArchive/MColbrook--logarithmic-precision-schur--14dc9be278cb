module
public import Schur.LeftLevelUpdate
public import Schur.FrameAssemblyValue
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem roundedMatrixMul_norm_common {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (q : ℝ) (hq : 0 ≤ q) (hqs : q ≤ 1/4)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b ≤ q)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (roundedMatrixMul b A B) ≤ (1+q)*spectralNorm A*spectralNorm B := by
  have herr := LevelUpdate.roundedMatrixMul_common_error hn b hb q hqs hkernel A B
  have ht := spectralNorm_add_le (roundedMatrixMul b A B-A*B) (A*B)
  rw [sub_add_cancel] at ht
  have hp := spectralNorm_mul_le A B
  nlinarith

theorem source_level_guards {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (H U Q S : Matrix (Fin n) (Fin n) ℂ) (q R K B V : ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hH : spectralNorm (H-U) ≤ q)
    (hQ : spectralNorm Q ≤ 2) (hS : spectralNorm S ≤ 2)
    (hq : 0 ≤ q) (hqs : q ≤ 1/4)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b ≤ q)
    (hR : 2 ≤ R) (hK : 0 ≤ K) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hKR : K ≤ R) (hBR : B ≤ R) (hVR : V ≤ R) :
    guardedMatrix R H=some H ∧
      guardedMatrix R (roundedMatrixMul b Q H)=some (roundedMatrixMul b Q H) ∧
      guardedMatrix R (roundedMatrixMul b H.conjTranspose S)=some (roundedMatrixMul b H.conjTranspose S) ∧
      guardedMatrix R (LevelUpdate.roundedSimilarityLeft b H S)=
        some (LevelUpdate.roundedSimilarityLeft b H S) := by
  have hUn := BasisAccumulation.unitary_spectralNorm_eq_one hn U hU
  have hHt := spectralNorm_add_le (H-U) U
  rw [sub_add_cancel,hUn] at hHt
  have hHn : spectralNorm H ≤ 5/4 := by linarith
  have hHH : spectralNorm H.conjTranspose ≤ 5/4 := by rw [spectralNorm_conjTranspose]; exact hHn
  have hfactor : 0 ≤ 1+q := by linarith
  have hH0 := spectralNorm_nonneg H
  have hQ0 := spectralNorm_nonneg Q
  have hS0 := spectralNorm_nonneg S
  have hHH0 := spectralNorm_nonneg H.conjTranspose
  have hL0 := spectralNorm_nonneg (roundedMatrixMul b H.conjTranspose S)
  have hQn : spectralNorm (roundedMatrixMul b Q H) ≤ 4 := by
    calc
      _ ≤ (1+q)*spectralNorm Q*spectralNorm H :=
        roundedMatrixMul_norm_common hn b hb q hq hqs hkernel Q H
      _ ≤ (5/4)*2*(5/4) := by gcongr; linarith
      _ ≤ 4 := by norm_num
  have hLn : spectralNorm (roundedMatrixMul b H.conjTranspose S) ≤ 4 := by
    calc
      _ ≤ (1+q)*spectralNorm H.conjTranspose*spectralNorm S :=
        roundedMatrixMul_norm_common hn b hb q hq hqs hkernel H.conjTranspose S
      _ ≤ (5/4)*(5/4)*2 := by gcongr; linarith
      _ ≤ 4 := by norm_num
  have hRaw : spectralNorm (LevelUpdate.roundedSimilarityLeft b H S) ≤ 10 := by
    calc
      _ ≤ (1+q)*spectralNorm (roundedMatrixMul b H.conjTranspose S)*spectralNorm H :=
        roundedMatrixMul_norm_common hn b hb q hq hqs hkernel _ H
      _ ≤ (5/4)*4*(5/4) := by gcongr; linarith
      _ ≤ 10 := by norm_num
  have hpositive : 0 ≤ 4*K*B+4*K*V := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · apply guardedMatrix_of_envelope R K B V H hR hK hB hV hKR hBR hVR
    linarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK hB hV hKR hBR hVR
    linarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK hB hV hKR hBR hVR
    linarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK hB hV hKR hBR hVR
    linarith
end SchurFormal.SubdivisionValue
