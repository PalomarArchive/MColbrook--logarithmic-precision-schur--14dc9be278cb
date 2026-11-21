module
public import Schur.SourceFrameCertificate
public import Schur.SourceLocalBlockData
public import Schur.SubdivisionPrefixProgress
public import Schur.RequestedSubdivisionControls
public import Schur.GaussianFreshRange
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ShiftedSign ComputedProjector Gaussian RandomWordVM
open ExplicitSchedule ControlGrowth CellSubdivision
set_option backward.isDefEq.respectTransparency false

/-- Only actual reachable, nontrivial range requests are required to be good. -/
@[expose] def ReachableRangePackets {cap n : ℕ} (tape : FairBitTape cap)
    (c : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes : List BlockNode) (initialBit initialEntry : ℕ) (zeta t : ℝ) : Prop :=
  ∀ before frames node rest bits entries,
    BlockPrefix tape c horizontal S nodes initialBit initialEntry before frames (node::rest) bits entries →
    1 < node.order →
    ∀ C : Matrix (Fin node.order) (Fin node.order) ℂ,
      extractBlockValue S (before.map BlockNode.order).sum node.order=some C →
    ∀ r : ℕ,
      RangeHistoryAdmissible
        (Matrix.toEuclideanCLM (n:=Fin node.order) (𝕜:=ℂ)
          (spectralCutProjector C horizontal (node.cell.midpoint horizontal))) r →
      r < node.order →
      RangeSampleWitness node.order r c.b c.seriesCount c.ell c.wordWidth
        (Matrix.toEuclideanCLM (n:=Fin node.order) (𝕜:=ℂ)
          (spectralCutProjector C horizontal (node.cell.midpoint horizontal)))
        zeta t (segmentTape tape bits ((node.order*r)*(c.wordWidth+c.wordWidth)))

theorem requested_process_blocks {cap n : ℕ} (tape : FairBitTape cap)
    (kd kp b : ℕ) (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam lam0 : Fin n→ℂ)
    (nodes : List BlockNode) (initialBit initialEntry : ℕ)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n)
    (hbudget : EntryBudget n nodes initialEntry)
    (alphaX alphaY : ℝ) (k : ℕ)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (hk : k < (requestParameters n kd kp).D)
    (hmask : maskedValue nodes (similarDiagonal V lam)=similarDiagonal V lam)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*(requestParameters n kd kp).K0)
    (hlam : Function.Injective lam)
    (hgap : ∀ i j,i≠j → (requestParameters n kd kp).g0/2 ≤ ‖lam i-lam j‖)
    (hgap0 : ∀ i j,i≠j → (requestParameters n kd kp).g0 ≤ ‖lam0 i-lam0 j‖)
    (hmatch : ∀ i,‖lam i-lam0 i‖ ≤ (requestParameters n kd kp).eta/4)
    (hCells : PartitionSpectralCells (similarDiagonal V lam) nodes lam0 (requestParameters n kd kp).eta)
    (hDepth : CellDepth (rootCell alphaX alphaY) k nodes)
    (hgrid : ∀ i (j : ℤ),
      (requestParameters n kd kp).eta ≤ |(lam0 i).re-(alphaX+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))| ∧
      (requestParameters n kd kp).eta ≤ |(lam0 i).im-(alphaY+
        (8/(2:ℝ)^(requestParameters n kd kp).H)*(j : ℝ))|)
    (hNorm : spectralNorm (similarDiagonal V lam) ≤ 2)
    (hPackets : ReachableRangePackets tape (requestedSubdivisionControls n kd kp b)
      (levelHorizontal k) (similarDiagonal V lam) nodes initialBit initialEntry
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s) :
    let c := requestedSubdivisionControls n kd kp b
    let p := requestParameters n kd kp
    let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
    ∃ work : List FrameData×ℕ×ℕ,
      processBlocks tape c (levelHorizontal k) (similarDiagonal V lam) nodes 0 initialBit initialEntry=some work ∧
      (∀ frame∈work.1,FrameCertificate (similarDiagonal V lam) lam0 p.eta q p.d frame) ∧
      BlockPrefix tape c (levelHorizontal k) (similarDiagonal V lam) nodes initialBit initialEntry
        nodes work.1 [] work.2.1 work.2.2 := by
  let c := requestedSubdivisionControls n kd kp b
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have geom := requested_global_geometry n kd kp b hv hb
  have dom := valid_parameters_domain n kd kp hv
  have bud := requestedSubdivisionControls_budgets n kd kp n b hv hv.1 le_rfl hb
  have hK0 : 1 ≤ p.K0 := by
    change 1 ≤ 3*p.t
    have ht : 1 ≤ p.t := dyadicRootUp_ge_one _ _
    linarith
  have hg : 0 < p.g0 := by change 0 < p.r/2; exact div_pos (gap_positive n kd kp) (by norm_num)
  have hsigma : 1 ≤ p.sigma := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
    have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hnR
    exact hsqrt.trans geom.sigma_lower
  have hqd : q ≤ p.d/128 := by
    apply geom.local_rounding.trans
    apply (div_le_div_iff₀ (by have h := dom.sigma_positive; positivity)
      (by norm_num : (0 : ℝ) < 128)).mpr
    nlinarith [dom.local_positive]
  apply BlockPrefix_process_complete tape c (levelHorizontal k) (similarDiagonal V lam) nodes
    initialBit initialEntry hpos hsum (FrameCertificate (similarDiagonal V lam) lam0 p.eta q p.d)
  · intro before frames node rest bits entries hp hs
    have hparts := BlockPrefix_old_decomposition hp
    have hs' : ((before++node::rest).map BlockNode.order).sum=n := by rw [← hparts]; exact hsum
    exact scalar_frameCertificate _ _ _ _ _ bud.hq bud.hd
      (before.map BlockNode.order).sum node hs (partition_extract_bound before rest node n hs')
  · intro before frames node rest bits entries hp hl
    rcases node with ⟨m,cell⟩
    have hparts := BlockPrefix_old_decomposition hp
    have hs' : ((before++(⟨m,cell⟩ : BlockNode)::rest).map BlockNode.order).sum=n := by
      rw [← hparts]; exact hsum
    have hbound := partition_extract_bound before rest (⟨m,cell⟩ : BlockNode) n hs'
    have hm : 1 ≤ m := by change 1 < m at hl; omega
    have hmn : m ≤ n := by change (before.map BlockNode.order).sum+m ≤ n at hbound; omega
    let C := (similarDiagonal V lam).submatrix
      (blockEmbedding n (before.map BlockNode.order).sum m hbound)
      (blockEmbedding n (before.map BlockNode.order).sum m hbound)
    have hC : extractBlockValue (similarDiagonal V lam) (before.map BlockNode.order).sum m=some C :=
      extractBlockValue_eq _ _ _ hbound
    obtain ⟨U,nu,labels,hDiag,hCond,hInjective,hLabels,hNear,hInside,hGap,hCn,hCut,hSep⟩ :=
      source_local_block_data (by omega : 0 < n) nodes hsum V lam lam0 hmask p.K0 p.g0 p.eta
        alphaX alphaY hK0 bud.heta.le hV hlam hgap hmatch hCells p.H k
        (by change k < 2*p.H at hk; exact hk) hDepth hx hy hgrid hNorm
        before rest ⟨m,cell⟩ hparts hl C hC
    have bm := requestedSubdivisionControls_budgets n kd kp m b hv hm hmn hb
    have hCond' : spectralNorm (U : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((U : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ p.K := hCond
    have hreserve : ¬(projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
        (cell.midpoint (levelHorizontal k)))=0 ∨
        projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
          (cell.midpoint (levelHorizontal k)))=m) →
      entries+m*projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
        (cell.midpoint (levelHorizontal k))) ≤ c.entryCap := by
      intro ht
      let r := projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
        (cell.midpoint (levelHorizontal k)))
      let rank : Fin (m+1) := ⟨r,Nat.lt_succ_of_le (projectorRangeRank_le U _)⟩
      exact BlockPrefix_packet_reservation hp rfl hpos hsum hbudget rank ht
    have hpacket : ¬(projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
        (cell.midpoint (levelHorizontal k)))=0 ∨
        projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
          (cell.midpoint (levelHorizontal k)))=m) →
      RangeSampleWitness m (projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
          (cell.midpoint (levelHorizontal k)))) c.b c.seriesCount c.ell c.wordWidth
        (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ)
          (spectralCutProjector C (levelHorizontal k) (cell.midpoint (levelHorizontal k))))
        p.zeta p.s (segmentTape tape bits ((m*projectorRangeRank U
          (shiftedEigenvalues (levelHorizontal k) nu (cell.midpoint (levelHorizontal k))))*
          (c.wordWidth+c.wordWidth))) := by
      intro ht
      have hr := projectorRangeRank_le U (shiftedEigenvalues (levelHorizontal k) nu
        (cell.midpoint (levelHorizontal k)))
      change projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
        (cell.midpoint (levelHorizontal k))) ≤ m at hr
      apply hPackets before frames ⟨m,cell⟩ rest bits entries hp hl C hC
        (projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu (cell.midpoint (levelHorizontal k))))
      · exact ⟨by omega,spectralCutProjector_comp C _ _,
          spectralCutProjector_rangeRank C _ _ U nu hDiag hInjective⟩
      · change projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
          (cell.midpoint (levelHorizontal k))) < m
        omega
    obtain ⟨out,hout,hcert⟩ := source_frame_certificate tape c (similarDiagonal V lam)
      (before.map BlockNode.order).sum bits entries cell (levelHorizontal k)
      p.K p.eta p.tau q p.VG p.epsilon p.zeta p.s p.d p.g0 bm
      (requestedSubdivisionControls_count n kd kp b) U nu lam0 labels C hC hDiag hCn hCut hCond'
      hSep hInjective hGap hgap0 hNear hInside hg hqd geom.level_margin geom.margin_gap
      (requestedSubdivisionControls_VG n kd kp b).le hreserve hpacket
    exact ⟨C,out,hC,hout,hcert⟩
end SchurFormal.SubdivisionValue
