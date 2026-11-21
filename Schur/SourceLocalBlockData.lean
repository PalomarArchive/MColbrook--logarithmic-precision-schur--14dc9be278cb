module
public import Schur.PartitionSpectralCells
public import Schur.SourceCellCuts
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton CellSubdivision ShiftedSign
set_option backward.isDefEq.respectTransparency false

theorem source_local_block_data {n : ℕ} (hn : 0 < n)
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam lam0 : Fin n→ℂ)
    (hmask : maskedValue nodes (similarDiagonal V lam)=similarDiagonal V lam)
    (K0 g0 eta alphaX alphaY : ℝ) (hK0 : 1 ≤ K0) (heta : 0 ≤ eta)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*K0)
    (hlam : Function.Injective lam)
    (hgap : ∀ i j,i≠j → g0/2 ≤ ‖lam i-lam j‖)
    (hmatch : ∀ i,‖lam i-lam0 i‖ ≤ eta/4)
    (hCells : PartitionSpectralCells (similarDiagonal V lam) nodes lam0 eta)
    (H k : ℕ) (hk : k < 2*H) (hDepth : CellDepth (rootCell alphaX alphaY) k nodes)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (hgrid : ∀ i (j : ℤ),
      eta ≤ |(lam0 i).re-(alphaX+(8/(2:ℝ)^H)*(j : ℝ))| ∧
      eta ≤ |(lam0 i).im-(alphaY+(8/(2:ℝ)^H)*(j : ℝ))|)
    (hNorm : spectralNorm (similarDiagonal V lam) ≤ 2)
    (pre post : List BlockNode) (node : BlockNode) (hparts : nodes=pre++node::post)
    (hlarge : 1 < node.order) (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (hExtract : extractBlockValue (similarDiagonal V lam) (pre.map BlockNode.order).sum node.order=some C) :
    ∃ (U : (Matrix (Fin node.order) (Fin node.order) ℂ)ˣ)
      (nu : Fin node.order→ℂ) (labels : Fin node.order→Fin n),
      C=similarDiagonal U nu ∧
      spectralNorm (U : Matrix (Fin node.order) (Fin node.order) ℂ)*
        spectralNorm ((U : Matrix (Fin node.order) (Fin node.order) ℂ)⁻¹) ≤ 3*(n : ℝ)*K0 ∧
      Function.Injective nu ∧ Function.Injective labels ∧
      (∀ j,‖nu j-lam0 (labels j)‖ ≤ eta/4) ∧
      (∀ j,node.cell.contains (lam0 (labels j))) ∧
      (∀ i j,i≠j → g0/2 ≤ ‖nu i-nu j‖) ∧ spectralNorm C ≤ 3 ∧
      |node.cell.midpoint (levelHorizontal k)| ≤ 5 ∧
      (∀ j,eta/2 ≤ |(shiftedEigenvalues (levelHorizontal k) nu
        (node.cell.midpoint (levelHorizontal k)) j).re|) := by
  have hs : ((pre++node::post).map BlockNode.order).sum=n := by rw [← hparts]; exact hsum
  have hmask' : maskedValue (pre++node::post) (similarDiagonal V lam)=similarDiagonal V lam := by
    rw [← hparts]
    exact hmask
  have hbound := partition_extract_bound pre post node n hs
  have hCvalue : C=(similarDiagonal V lam).submatrix
      (blockEmbedding n (pre.map BlockNode.order).sum node.order hbound)
      (blockEmbedding n (pre.map BlockNode.order).sum node.order hbound) := by
    rw [extractBlockValue_eq _ _ _ hbound] at hExtract
    exact (Option.some.inj hExtract).symm
  obtain ⟨U,nu,labels,hC,hCond,hInjective,hLabels,hNear,hGap⟩ :=
    current_partition_block_data hn pre post node hs (by omega) V lam lam0 hmask'
      K0 g0 eta hK0 hV hlam hgap hmatch
  have hDiag : C=similarDiagonal U nu := hCvalue.trans hC
  have hnu : Function.Injective nu := by
    intro i j hij
    apply hInjective
    apply hlam
    rw [← hLabels i,← hLabels j]
    exact hij
  have hCell := hCells pre node post hparts hlarge C hExtract
  have hCellDiag : SpectralCellInvariant (similarDiagonal U nu) node.cell lam0 eta := by
    rw [← hDiag]
    exact hCell
  have hInside := spectralCellInvariant_labels U nu node.cell lam0 labels eta hCellDiag hNear
  have hnode : node ∈ nodes := by rw [hparts]; simp
  obtain ⟨choices,hPath⟩ := hDepth node hnode hlarge
  have hCut : |node.cell.midpoint (levelHorizontal k)| ≤ 5 := by
    rw [hPath]
    exact levelPath_midpoint_bound alphaX alphaY hx hy choices k
  have hSep : ∀ j,eta/2 ≤ |(shiftedEigenvalues (levelHorizontal k) nu
      (node.cell.midpoint (levelHorizontal k)) j).re| := by
    rw [hPath]
    exact levelPath_cut_separation alphaX alphaY eta H k choices hk heta lam0 nu labels hNear hgrid
  have hCn : spectralNorm C ≤ 3 := by
    rw [hCvalue]
    exact (MatrixCompression.principal_submatrix_spectralNorm_le _ _).trans (hNorm.trans (by norm_num))
  exact ⟨U,nu,labels,hDiag,hCond,hnu,hInjective,hNear,hInside,hGap,hCn,hCut,hSep⟩
end SchurFormal.SubdivisionValue
