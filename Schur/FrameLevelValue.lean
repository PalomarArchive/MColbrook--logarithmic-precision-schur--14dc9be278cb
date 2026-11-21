module
public import Schur.FrameSimilarityValue
public import Schur.LevelGuardsValue
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem assembled_local_discard {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (Z : ∀ i : Fin frames.length,
      Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : maskedValue (frames.map FrameData.oldNode) S=S)
    (M : ℝ) (hM : 0 ≤ M)
    (hlocal : ∀ i,spectralNorm (maskedValue (frames.get i).children
      ((Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i)-
      (Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i) ≤ M) :
    let U := BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z
    spectralNorm (maskedValue (frames.flatMap FrameData.children) (U.conjTranspose*S*U)-
      U.conjTranspose*S*U) ≤ M := by
  dsimp only
  apply maskedValue_difference_norm frames hsum hp hv _ 
    (assembled_similarity_preserves_parent_mask frames hsum hp Z S hS) M hM
  intro i
  rw [frameDiagonalBlock_similarity]
  exact hlocal i

theorem frame_masked_update_error {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (q d sigma : ℝ) (hq : 0 ≤ q) (hqs : q ≤ 1/4) (hd : 0 < d)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b ≤ q)
    (hsigma : Real.sqrt (n : ℝ) ≤ sigma) (hqbudget : q ≤ d/(128*sigma))
    (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hchildren : ((frames.flatMap FrameData.children).map BlockNode.order).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (Z : ∀ i : Fin frames.length,
      Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (hZ : ∀ i,Z i ∈ Matrix.unitaryGroup (Fin (frameSize frames i)) ℂ)
    (hlocalQ : ∀ i,spectralNorm ((frames.get i).basis-Z i) ≤ q)
    (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : maskedValue (frames.map FrameData.oldNode) S=S) (hSn : spectralNorm S ≤ 2)
    (hlocalD : ∀ i,spectralNorm (maskedValue (frames.get i).children
      ((Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i)-
      (Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i) ≤ 9*d/16) :
    let U := BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z
    spectralNorm (maskedValue (frames.flatMap FrameData.children)
      (LevelUpdate.roundedSimilarityLeft b (assembleFrames n frames) S)-U.conjTranspose*S*U) < d := by
  dsimp only
  let U := BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z
  have hU := BlockAssembly.assembledBlocks_unitary (frameSize frames) (frameIndexEquiv frames hsum) Z hZ
  have hH := assembleFrames_uniform_error frames hsum hp Z q hq hlocalQ
  have hD := assembled_local_discard frames hsum hp hv Z S hS (9*d/16) (by positivity) hlocalD
  let keep : Fin n→Fin n→Bool := fun i j =>
    match rowBlockStart (frames.flatMap FrameData.children) 0 i.val with
    | some start => decide (start ≤ j.val)
    | none => false
  have hmask (A : Matrix (Fin n) (Fin n) ℂ) :
      maskedValue (frames.flatMap FrameData.children) A=entryMask keep A :=
    maskedValue_eq_entryMask _ hchildren A
  have hdiscard : spectralNorm (entryMask keep (U.conjTranspose*S*U)-U.conjTranspose*S*U) ≤ 9*d/16 := by
    rw [← hmask]
    exact hD
  have he := LevelUpdate.roundedMaskedLevelUpdateLeft_error hn b hb q d sigma hq hqs hd hkernel
    hsigma hqbudget (assembleFrames n frames) U S keep hU hH hSn hdiscard
  simpa only [LevelUpdate.roundedMaskedLevelUpdateLeft,← hmask] using he

theorem levelValue_of_process {cap n : ℕ} (hn : 1 ≤ n) (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (s : State n) (work : List FrameData×ℕ×ℕ)
    (hprocess : processBlocks tape p horizontal s.S s.nodes 0 s.usedBits s.usedEntries=some work)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (q K B V : ℝ) (hb : 2 ≤ p.b)
    (hq : 0 ≤ q) (hqs : q ≤ 1/4)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit p.b ≤ q)
    (hH : spectralNorm (assembleFrames n work.1-U) ≤ q)
    (hQ : spectralNorm s.Q ≤ 2) (hS : spectralNorm s.S ≤ 2)
    (hR : 2 ≤ p.magnitude) (hK : 0 ≤ K) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hKR : K ≤ p.magnitude) (hBR : B ≤ p.magnitude) (hVR : V ≤ p.magnitude) :
    levelValue tape p horizontal s=some
      ⟨maskedValue (work.1.flatMap FrameData.children)
          (LevelUpdate.roundedSimilarityLeft p.b (assembleFrames n work.1) s.S),
        roundedMatrixMul p.b s.Q (assembleFrames n work.1),
        work.1.flatMap FrameData.children,work.2.1,work.2.2⟩ := by
  obtain ⟨hYg,hQg,hLg,hRawg⟩ := source_level_guards hn p.b hb
    (assembleFrames n work.1) U s.Q s.S q p.magnitude K B V hU hH hQ hS hq hqs hkernel
    hR hK hB hV hKR hBR hVR
  simp only [LevelUpdate.roundedSimilarityLeft,LevelUpdate.roundedTripleProductLeft] at hRawg ⊢
  simp [levelValue,hprocess,hYg,hQg,hLg,hRawg]

end SchurFormal.SubdivisionValue
