module
public import Schur.FrameLevelValue
public import Schur.TerminalErrors
public import Schur.GlobalLevelInvariant
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
open BasisAccumulation GlobalLevelInvariant
set_option backward.isDefEq.respectTransparency false

@[expose] def NumericState {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (q d : ℝ) (k : ℕ) (s : State n) : Prop :=
  ∃ W F : Matrix (Fin n) (Fin n) ℂ,
    W ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    s.S=W.conjTranspose*(M0+F)*W ∧ spectralNorm F ≤ (k : ℝ)*d ∧
    1+spectralNorm (s.Q-W) ≤ (1+q)^(2*k)

theorem initialState_numeric {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (q d alphaX alphaY : ℝ) (start used : ℕ) :
    NumericState M0 q d 0 (initialState M0 alphaX alphaY start used) := by
  refine ⟨1,0,(Matrix.unitaryGroup (Fin n) ℂ).one_mem,?_,?_,?_⟩ <;>
    simp [initialState,spectralNorm_zero]

theorem numericState_domain {n : ℕ} (hn : 1 ≤ n)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (q d : ℝ) (k : ℕ) (s : State n)
    (hstate : NumericState M0 q d k s) (hq : 0 ≤ q)
    (hM0 : spectralNorm M0 ≤ 3/2) (hkd : (k : ℝ)*d ≤ 1/4)
    (hkq : ((2*k : ℕ) : ℝ)*q ≤ 1/2) :
    spectralNorm s.S < 2 ∧ spectralNorm s.Q ≤ 2 := by
  obtain ⟨W,F,hW,hS,hF,hQ⟩ := hstate
  have hWn := unitary_spectralNorm_eq_one hn W hW
  have hSn : spectralNorm s.S ≤ spectralNorm M0+spectralNorm F := by
    calc
      _ = spectralNorm (W.conjTranspose*(M0+F)*W) := congrArg spectralNorm hS
      _ ≤ spectralNorm W.conjTranspose*spectralNorm (M0+F)*spectralNorm W :=
        (spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (spectralNorm_mul_le _ _) (spectralNorm_nonneg _))
      _ = spectralNorm (M0+F) := by rw [spectralNorm_conjTranspose,hWn]; ring
      _ ≤ _ := spectralNorm_add_le _ _
  have hQn := spectralNorm_add_le (s.Q-W) W
  rw [sub_add_cancel,hWn] at hQn
  have hp := one_add_pow_linear_bound q hq (2*k) hkq
  refine ⟨by linarith,?_⟩
  linarith

theorem numericState_advance {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (q d : ℝ) (k : ℕ) (s t : State n)
    (hstate : NumericState M0 q d k s) (hq : 0 ≤ q) (hqs : q ≤ 1/4)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b ≤ q)
    (H U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hH : spectralNorm (H-U) ≤ q)
    (hSstep : spectralNorm (t.S-U.conjTranspose*s.S*U) ≤ d)
    (hQstep : t.Q=roundedMatrixMul b s.Q H) :
    NumericState M0 q d (k+1) t := by
  obtain ⟨W,F,hW,hS,hF,hQ⟩ := hstate
  let W' := W*U
  let F' := W'*t.S*W'.conjTranspose-M0
  have hW' : W' ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    (Matrix.unitaryGroup (Fin n) ℂ).mul_mem hW hU
  have hUright : U*U.conjTranspose=1 := hU.2
  have hWleft : W'.conjTranspose*W'=1 := hW'.1
  have hprev := terminalInvariant_transport W M0 F s.S hW.2 hS
  have hbase : W'*(U.conjTranspose*s.S*U)*W'.conjTranspose=M0+F := by
    dsimp only [W']
    rw [Matrix.conjTranspose_mul]
    calc
      _ = W*(U*U.conjTranspose)*s.S*(U*U.conjTranspose)*W.conjTranspose := by noncomm_ring
      _ = _ := by rw [hUright]; simpa only [mul_one,one_mul] using hprev
  have hinc : F'-F=W'*(t.S-U.conjTranspose*s.S*U)*W'.conjTranspose := by
    rw [mul_sub,sub_mul,hbase]
    dsimp only [F']
    abel
  have hincn : spectralNorm (F'-F) ≤ d := by
    rw [hinc]
    exact (unitary_conjugation_norm_le hn W' _ hW').trans hSstep
  have hFn : spectralNorm F' ≤ ((k+1 : ℕ) : ℝ)*d := by
    have ht := spectralNorm_add_le (F'-F) F
    rw [sub_add_cancel] at ht
    simp only [Nat.cast_succ]
    linarith
  have hFt : M0+F'=W'*t.S*W'.conjTranspose := by dsimp [F']; abel
  have hSt : t.S=W'.conjTranspose*(M0+F')*W' := by
    rw [hFt]
    symm
    calc
      _ = (W'.conjTranspose*W')*t.S*(W'.conjTranspose*W') := by noncomm_ring
      _ = _ := by rw [hWleft]; simp
  have hBasis := roundedBasis_one_step hn b hb s.Q W H U q hq hqs hkernel hW hU hH
  have hQt : 1+spectralNorm (t.Q-W') ≤ (1+q)^(2*(k+1)) := by
    rw [hQstep]
    calc
      _ ≤ (1+q)^2*(1+spectralNorm (s.Q-W)) := hBasis
      _ ≤ (1+q)^2*(1+q)^(2*k) := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  exact ⟨W',F',hW',hSt,hFn,hQt⟩

theorem numericState_terminal_errors {n : ℕ} (hn : 1 ≤ n)
    (A M0 : Matrix (Fin n) (Fin n) ℂ) (q d delta : ℝ) (k D : ℕ) (s : State n)
    (hstate : NumericState M0 q d k s)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta < 1/2)
    (hk : k ≤ D) (hM0 : spectralNorm M0 ≤ 3/2)
    (hDd : (D : ℝ)*d ≤ delta/12) (hDq : (D : ℝ)*q ≤ delta/1024)
    (hA : spectralNorm (A-M0) ≤ delta/3) :
    spectralNorm (A-s.Q*s.S*s.Q.conjTranspose) < delta ∧
      spectralNorm (s.Q.conjTranspose*s.Q-1) < delta := by
  have hkR : (k : ℝ) ≤ D := by exact_mod_cast hk
  have hkd := mul_le_mul_of_nonneg_right hkR hd
  have hkq := mul_le_mul_of_nonneg_right hkR hq
  have htwok : ((2*k : ℕ) : ℝ)*q ≤ 1/2 := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith
  have hdomain := numericState_domain hn M0 q d k s hstate hq hM0 (by linarith) htwok
  obtain ⟨W,F,hW,hS,hF,hBasis⟩ := hstate
  have hFdelta : spectralNorm F ≤ delta/12 := by linarith
  have hp := one_add_pow_linear_bound q hq (2*k) htwok
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hp
  have hQdelta : spectralNorm (s.Q-W) ≤ delta/256 := by nlinarith
  exact terminalJointErrors_of_unitary (by omega : 0 < n) A W M0 F s.Q s.S delta
    hdelta hdelta1 hW hA hFdelta hS (by linarith [hdomain.1]) hQdelta


theorem frame_level_numeric {cap n : ℕ} (hn : 1 ≤ n) (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (M0 : Matrix (Fin n) (Fin n) ℂ)
    (q d sigma K B V : ℝ) (k : ℕ) (s : State n) (work : List FrameData×ℕ×ℕ)
    (hstate : NumericState M0 q d k s) (hM0 : spectralNorm M0 ≤ 3/2)
    (hkd : (k : ℝ)*d ≤ 1/4) (hkq : ((2*k : ℕ) : ℝ)*q ≤ 1/2)
    (hb : 2 ≤ p.b) (hq : 0 ≤ q) (hqs : q ≤ 1/4) (hd : 0 < d)
    (hkernel : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit p.b ≤ q)
    (hsigma : Real.sqrt (n : ℝ) ≤ sigma) (hbudget : q ≤ d/(128*sigma))
    (hR : 2 ≤ p.magnitude) (hK : 0 ≤ K) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hKR : K ≤ p.magnitude) (hBR : B ≤ p.magnitude) (hVR : V ≤ p.magnitude)
    (hpos : PositiveNodes s.nodes) (hsum : (s.nodes.map BlockNode.order).sum=n)
    (hmask : maskedValue s.nodes s.S=s.S)
    (hprocess : processBlocks tape p horizontal s.S s.nodes 0 s.usedBits s.usedEntries=some work)
    (hframesum : (work.1.map (fun f => f.oldNode.order)).sum=n)
    (Z : ∀ i : Fin work.1.length,
      Matrix (Fin (frameSize work.1 i)) (Fin (frameSize work.1 i)) ℂ)
    (hZ : ∀ i,Z i ∈ Matrix.unitaryGroup (Fin (frameSize work.1 i)) ℂ)
    (hlocalQ : ∀ i,spectralNorm ((work.1.get i).basis-Z i) ≤ q)
    (hlocalD : ∀ i,spectralNorm (maskedValue (work.1.get i).children
      ((Z i).conjTranspose*frameDiagonalBlock work.1 hframesum s.S i*Z i)-
      (Z i).conjTranspose*frameDiagonalBlock work.1 hframesum s.S i*Z i) ≤ 9*d/16) :
    ∃ next : State n,levelValue tape p horizontal s=some next ∧
      NumericState M0 q d (k+1) next := by
  obtain ⟨hOld,hPlaced,hPositive,hSum,hEnd⟩ := processBlocks_some_structure tape p horizontal
    s.S s.nodes 0 s.usedBits s.usedEntries work hpos hprocess
  have hChildren : ((work.1.flatMap FrameData.children).map BlockNode.order).sum=n :=
    hSum.trans hsum
  have hValid := processBlocks_some_validChildren tape p horizontal s.S s.nodes
    0 s.usedBits s.usedEntries work hprocess
  have hSparent : maskedValue (work.1.map FrameData.oldNode) s.S=s.S := by
    rw [hOld]
    exact hmask
  let H := assembleFrames n work.1
  let U := BlockAssembly.assembledBlocks (frameSize work.1) (frameIndexEquiv work.1 hframesum) Z
  have hU := BlockAssembly.assembledBlocks_unitary (frameSize work.1)
    (frameIndexEquiv work.1 hframesum) Z hZ
  have hH := assembleFrames_uniform_error work.1 hframesum hPlaced Z q hq hlocalQ
  have hDomain := numericState_domain hn M0 q d k s hstate hq hM0 hkd hkq
  let next : State n :=
    ⟨maskedValue (work.1.flatMap FrameData.children) (LevelUpdate.roundedSimilarityLeft p.b H s.S),
      roundedMatrixMul p.b s.Q H,work.1.flatMap FrameData.children,work.2.1,work.2.2⟩
  have hExecute := levelValue_of_process hn tape p horizontal s work hprocess U hU
    q K B V hb hq hqs hkernel hH hDomain.2 hDomain.1.le hR hK hB hV hKR hBR hVR
  have hError : spectralNorm (next.S-U.conjTranspose*s.S*U) < d :=
    frame_masked_update_error hn p.b hb q d sigma hq hqs hd hkernel hsigma hbudget work.1
      hframesum hChildren hPlaced hValid Z hZ hlocalQ s.S hSparent hDomain.1.le hlocalD
  refine ⟨next,hExecute,?_⟩
  exact numericState_advance hn p.b hb M0 q d k s next hstate hq hqs hkernel
    H U hU hH hError.le rfl

end SchurFormal.SubdivisionValue
