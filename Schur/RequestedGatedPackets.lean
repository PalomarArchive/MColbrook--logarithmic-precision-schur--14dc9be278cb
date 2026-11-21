module
public import Schur.GatedRangePackets
public import Schur.SourceLocalBlockData
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ShiftedSign ComputedProjector Gaussian RandomWordVM
open ExplicitSchedule ControlGrowth CellSubdivision
set_option backward.isDefEq.respectTransparency false

theorem requested_gated_packets_reachable {cap n : ℕ} (tape : FairBitTape cap)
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
    (hPackets : GatedRangePackets tape (requestedSubdivisionControls n kd kp b)
      (levelHorizontal k) (similarDiagonal V lam) nodes initialBit initialEntry
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s) :
    ReachableRangePackets tape (requestedSubdivisionControls n kd kp b)
      (levelHorizontal k) (similarDiagonal V lam) nodes initialBit initialEntry
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s := by
  let c := requestedSubdivisionControls n kd kp b
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have bud := requestedSubdivisionControls_budgets n kd kp n b hv hv.1 le_rfl hb
  have hK0 : 1 ≤ p.K0 := by
    change 1 ≤ 3*p.t
    have ht : 1 ≤ p.t := dyadicRootUp_ge_one _ _
    linarith
  apply gatedRangePackets_to_reachable tape c (levelHorizontal k) (similarDiagonal V lam)
    nodes initialBit initialEntry p.zeta p.s rfl hpos hsum hbudget ?_ hPackets
  intro before frames node rest bits entries hp hl C hC r hadm
  rcases node with ⟨m,cell⟩
  have hparts := BlockPrefix_old_decomposition hp
  have hs' : ((before++(⟨m,cell⟩ : BlockNode)::rest).map BlockNode.order).sum=n := by
    rw [← hparts]; exact hsum
  have hbound := partition_extract_bound before rest (⟨m,cell⟩ : BlockNode) n hs'
  have hm : 1 ≤ m := by change 1 < m at hl; omega
  have hmn : m ≤ n := by change (before.map BlockNode.order).sum+m ≤ n at hbound; omega
  obtain ⟨U,nu,labels,hDiag,hCond,hInjective,hLabels,hNear,hInside,hGap,hCn,hCut,hSep⟩ :=
    source_local_block_data (by have hn := hv.1; omega) nodes hsum V lam lam0 hmask p.K0 p.g0 p.eta
      alphaX alphaY hK0 bud.heta.le hV hlam hgap hmatch hCells p.H k
      (by change k < 2*p.H at hk; exact hk) hDepth hx hy hgrid hNorm
      before rest ⟨m,cell⟩ hparts hl C hC
  have bm := requestedSubdivisionControls_budgets n kd kp m b hv hm hmn hb
  have hCond' : spectralNorm (U : Matrix (Fin m) (Fin m) ℂ)*
    spectralNorm ((U : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ p.K := hCond
  have hProbe := source_rank_probe b p.K p.eta p.tau q c.magnitude p.VG p.epsilon p.zeta p.s p.d
    bm U nu C hDiag (levelHorizontal k) (cell.midpoint (levelHorizontal k)) hCn hCut hCond' hSep
  have hRank := spectralCutProjector_rangeRank C (levelHorizontal k) (cell.midpoint (levelHorizontal k))
    U nu hDiag hInjective
  have hr : projectorRangeRank U (shiftedEigenvalues (levelHorizontal k) nu
      (cell.midpoint (levelHorizontal k)))=r := hRank.symm.trans hadm.2.2
  change localRankValue b (scalarSignCountN (162/p.eta) (scalarSignCountJ p.K p.tau))
    c.magnitude (levelHorizontal k) (cell.midpoint (levelHorizontal k)) C=some r
  rw [hProbe,hr]
end SchurFormal.SubdivisionValue
