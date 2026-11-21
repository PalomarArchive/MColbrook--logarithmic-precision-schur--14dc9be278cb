module
public import Schur.RequestedInvariantData
public import Schur.FrameChildrenCells
public import Schur.LevelValueOutput
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ExplicitSchedule ControlGrowth CellSubdivision
set_option backward.isDefEq.respectTransparency false

theorem requested_level_invariant {cap n : ℕ} (tape : FairBitTape cap)
    (kd kp b : ℕ) (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (alphaX alphaY : ℝ) (k : ℕ) (s : State n)
    (hinv : SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
      ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
      (requestParameters n kd kp).eta k s)
    (hk : k < (requestParameters n kd kp).D)
    (hM0 : spectralNorm (similarDiagonal V0 lam0) ≤ 3/2)
    (hV0 : spectralNorm (V0 : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V0 : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ (requestParameters n kd kp).K0)
    (hgap0 : ∀ i j,i≠j → (requestParameters n kd kp).g0 ≤ ‖lam0 i-lam0 j‖)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (hgrid : ∀ i (j : ℤ),
      (requestParameters n kd kp).eta ≤ |(lam0 i).re-(alphaX+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))| ∧
      (requestParameters n kd kp).eta ≤ |(lam0 i).im-(alphaY+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))|)
    (hPackets : ReachableRangePackets tape (requestedSubdivisionControls n kd kp b)
      (levelHorizontal k) s.S s.nodes s.usedBits s.usedEntries
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s) :
    ∃ next : State n,
      levelValue tape (requestedSubdivisionControls n kd kp b) (levelHorizontal k) s=some next ∧
      SubdivisionInvariant (similarDiagonal V0 lam0) lam0 (rootCell alphaX alphaY)
        ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
        (requestParameters n kd kp).eta (k+1) next := by
  let c := requestedSubdivisionControls n kd kp b
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have geom := requested_global_geometry n kd kp b hv hb
  have dom := valid_parameters_domain n kd kp hv
  have bud := requestedSubdivisionControls_budgets n kd kp n b hv hv.1 le_rfl hb
  have hDomain := requested_invariant_domain kd kp b hv hb _ lam0 _ k s hinv hk.le hM0
  obtain ⟨V,lam,hDiag,hV,hlam,hMatch,hGap⟩ :=
    requested_invariant_spectral_data kd kp b hv hb V0 lam0 _ k s hinv hk.le hV0 hgap0
  have hmask : maskedValue s.nodes (similarDiagonal V lam)=similarDiagonal V lam := by
    rw [← hDiag]; exact hinv.masked
  have hCells : PartitionSpectralCells (similarDiagonal V lam) s.nodes lam0 p.eta := by
    rw [← hDiag]; exact hinv.cells
  have hPackets' : ReachableRangePackets tape c (levelHorizontal k) (similarDiagonal V lam)
      s.nodes s.usedBits s.usedEntries p.zeta p.s := by rw [← hDiag]; exact hPackets
  obtain ⟨work,hprocess,hcert,hprefix⟩ := requested_process_blocks tape kd kp b hv hb V lam lam0
    s.nodes s.usedBits s.usedEntries hinv.positive hinv.total hinv.entries alphaX alphaY k hx hy hk
    hmask hV hlam hGap hgap0 hMatch hCells hinv.depth hgrid (by rw [← hDiag]; exact hDomain.1.le)
    hPackets'
  have hprocess' : processBlocks tape c (levelHorizontal k) s.S s.nodes 0 s.usedBits s.usedEntries=some work := by
    rw [hDiag]; exact hprocess
  have hcert' : ∀ frame∈work.1,FrameCertificate s.S lam0 p.eta q p.d frame := by
    rw [hDiag]; exact hcert
  obtain ⟨hOld,hPlaced,hPositive,hSum,hEnd⟩ := processBlocks_some_structure tape c (levelHorizontal k)
    s.S s.nodes 0 s.usedBits s.usedEntries work hinv.positive hprocess'
  have hframesum : (work.1.map (fun f => f.oldNode.order)).sum=n := by
    have hh := congrArg (fun L : List BlockNode => (L.map BlockNode.order).sum) hOld
    simp only [List.map_map,Function.comp_def] at hh
    exact hh.trans hinv.total
  have hValid := processBlocks_some_validChildren tape c (levelHorizontal k) s.S s.nodes
    0 s.usedBits s.usedEntries work hprocess'
  obtain ⟨Z,hZ,hClose,hDiscard,hChild⟩ :=
    frameCertificate_comparisons s.S lam0 p.eta q p.d work.1 hframesum hPlaced hcert'
  have hkR : (k : ℝ) ≤ p.D := Nat.cast_le.mpr hk.le
  have hkd := mul_le_mul_of_nonneg_right hkR dom.local_positive.le
  have hkq := mul_le_mul_of_nonneg_right hkR bud.hq
  have hdhalf : p.delta < 1/2 := dyadicValue_lt_half kd hv.2.1
  have hkd' : (k : ℝ)*p.d ≤ 1/4 := by linarith [geom.level_sum,geom.global_tolerance]
  have hkq' : ((2*k : ℕ) : ℝ)*q ≤ 1/2 := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [geom.total_rounding]
  obtain ⟨next,hLevel,hNumeric⟩ := frame_level_numeric hv.1 tape c (levelHorizontal k)
    (similarDiagonal V0 lam0) q p.d p.sigma p.K (162/p.eta) p.VG k s work hinv.numeric hM0
    hkd' hkq' bud.hb bud.hq bud.hqsmall dom.local_positive le_rfl geom.sigma_lower
    geom.local_rounding bud.hR (by linarith [bud.hK])
    (by have h := bud.heta; positivity) (by linarith [bud.hVG])
    bud.hKR bud.hBR bud.hVGR hinv.positive hinv.total hinv.masked hprocess' hframesum Z hZ hClose hDiscard
  have hout := levelValue_some_output tape c (levelHorizontal k) s next work hprocess' hLevel
  have hH := assembleFrames_uniform_error work.1 hframesum hPlaced Z q bud.hq hClose
  let raw := LevelUpdate.roundedSimilarityLeft c.b (assembleFrames n work.1) s.S
  have hLocalCells : ∀ i : Fin work.1.length,
      BlockSpectralCells (maskedValue (work.1.get i).children (frameDiagonalBlock work.1 hframesum raw i))
        (work.1.get i).children lam0 p.eta := by
    intro i
    apply hChild i
    exact frame_raw_block_error hv.1 c.b bud.hb q bud.hq bud.hqsmall le_rfl
      work.1 hframesum Z hZ hH s.S hDomain.1.le i
  have hNextCells : PartitionSpectralCells next.S next.nodes lam0 p.eta := by
    rw [hout.1,hout.2.2.1]
    exact frame_children_spectralCells raw work.1 hframesum hPlaced hValid lam0 p.eta hLocalCells
  have hPart := levelValue_some_partition tape c (levelHorizontal k) s next hinv.positive hLevel
  refine ⟨next,hLevel,hNumeric,hPart.1,hPart.2,
    levelValue_some_mask_fixed tape c (levelHorizontal k) s next hLevel,
    levelValue_some_cellDepth tape c _ k s next hinv.depth hLevel,hNextCells,?_⟩
  exact levelValue_some_entryBudget tape c (levelHorizontal k) s next rfl hinv.positive hinv.total hinv.entries hLevel
end SchurFormal.SubdivisionValue
