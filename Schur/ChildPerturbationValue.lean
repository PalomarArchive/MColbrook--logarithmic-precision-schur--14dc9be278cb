module
public import Schur.FrameSimilarityValue
public import Schur.LeftLevelUpdate
public import Schur.SplitMaskValue
public import Schur.LocalChildMatching
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem splitChildren_submatrix_same_side (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (A : Matrix (Fin node.order) (Fin node.order) ℂ)
    {r : ℕ} (idx : Fin r↪Fin node.order) (selected : Bool)
    (hidx : ∀ j,decide ((idx j).val < rank.val)=selected) :
    (maskedValue (splitChildren node horizontal rank) A).submatrix idx idx=A.submatrix idx idx := by
  have hm := maskedValue_splitChildren node horizontal rank A
  have he : (maskedValue (splitChildren node horizontal rank) A-A).submatrix idx idx=0 := by
    rw [hm]
    ext i j
    cases selected <;>
      simp [Matrix.submatrix_apply,RangeAlignment.lowerLeftMask,entryMask,hidx i,hidx j]
  have hh (i j : Fin r) := congrArg (fun T : Matrix (Fin r) (Fin r) ℂ => T i j) he
  ext i j
  have ht := hh i j
  simpa only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.zero_apply,sub_eq_zero] using ht

theorem aligned_raw_frame_error {m : ℕ} (hm : 0 < m)
    (C Z Z0 raw : Matrix (Fin m) (Fin m) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (q d : ℝ) (hd : 0 ≤ d) (hq : q ≤ d/128)
    (hC : spectralNorm C ≤ 3)
    (hclose : spectralNorm (Z0-Z) ≤ 3*d/32)
    (hraw : spectralNorm (raw-Z.conjTranspose*C*Z) ≤ 12*q) :
    spectralNorm (raw-Z0.conjTranspose*C*Z0) ≤ d := by
  have hreverse : spectralNorm (Z-Z0) ≤ 3*d/32 := by
    simpa only [spectralNorm_eq_l2_opNorm,norm_sub_rev] using hclose
  have hrot := RangeAlignment.unitary_similarity_difference hm C Z Z0 hZ hZ0
  have hrotcap : spectralNorm (Z.conjTranspose*C*Z-Z0.conjTranspose*C*Z0) ≤ 9*d/16 := by
    calc
      _ ≤ 2*spectralNorm C*spectralNorm (Z-Z0) := hrot
      _ ≤ 2*3*(3*d/32) := by gcongr; exact spectralNorm_nonneg _
      _ = _ := by ring
  have ht := spectralNorm_add_le (raw-Z.conjTranspose*C*Z)
    (Z.conjTranspose*C*Z-Z0.conjTranspose*C*Z0)
  rw [sub_add_sub_cancel] at ht
  linarith

theorem frame_raw_block_error {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (q : ℝ) (hq : 0 ≤ q) (hqs : q ≤ 1/4)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b ≤ q)
    (frames : List FrameData) (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (Z : ∀ i : Fin frames.length,
      Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (hZ : ∀ i,Z i ∈ Matrix.unitaryGroup (Fin (frameSize frames i)) ℂ)
    (hH : spectralNorm (assembleFrames n frames-
      BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z) ≤ q)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : spectralNorm S ≤ 2) (i : Fin frames.length) :
    spectralNorm (frameDiagonalBlock frames hsum
      (LevelUpdate.roundedSimilarityLeft b (assembleFrames n frames) S) i-
      (Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i) ≤ 12*q := by
  let e := frameIndexEquiv frames hsum
  let idx : Fin (frameSize frames i)↪Fin n :=
    ⟨fun r => e ⟨i,r⟩,by
      intro a c h
      apply Fin.ext
      exact congrArg (fun x : Σ j : Fin frames.length,Fin (frameSize frames j) => x.2.val) (e.injective h)⟩
  let U := BlockAssembly.assembledBlocks (frameSize frames) e Z
  have hU := BlockAssembly.assembledBlocks_unitary (frameSize frames) e Z hZ
  have he := LevelUpdate.roundedSimilarityLeft_error hn b hb q hq hqs hkernel
    (assembleFrames n frames) U S hU hH hS
  have hc := MatrixCompression.principal_submatrix_spectralNorm_le idx
    (LevelUpdate.roundedSimilarityLeft b (assembleFrames n frames) S-U.conjTranspose*S*U)
  have hblock := frameDiagonalBlock_similarity frames hsum Z S i
  change frameDiagonalBlock frames hsum (U.conjTranspose*S*U) i=_ at hblock
  rw [← hblock]
  exact hc.trans he

theorem aligned_masked_child_error (node : BlockNode) (hm : 0 < node.order)
    (horizontal : Bool) (rank : Fin (node.order+1))
    (C Z Z0 raw : Matrix (Fin node.order) (Fin node.order) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin node.order) ℂ)
    (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin node.order) ℂ)
    (q d : ℝ) (hd : 0 ≤ d) (hq : q ≤ d/128)
    (hC : spectralNorm C ≤ 3) (hclose : spectralNorm (Z0-Z) ≤ 3*d/32)
    (hraw : spectralNorm (raw-Z.conjTranspose*C*Z) ≤ 12*q)
    {r : ℕ} (idx : Fin r↪Fin node.order) (selected : Bool)
    (hidx : ∀ j,decide ((idx j).val < rank.val)=selected) :
    spectralNorm ((maskedValue (splitChildren node horizontal rank) raw).submatrix idx idx-
      (Z0.conjTranspose*C*Z0).submatrix idx idx) ≤ d := by
  rw [splitChildren_submatrix_same_side node horizontal rank raw idx selected hidx]
  have hc := MatrixCompression.principal_submatrix_spectralNorm_le idx
    (raw-Z0.conjTranspose*C*Z0)
  exact hc.trans (aligned_raw_frame_error hm C Z Z0 raw hZ hZ0 q d hd hq hC hclose hraw)
end SchurFormal.SubdivisionValue
