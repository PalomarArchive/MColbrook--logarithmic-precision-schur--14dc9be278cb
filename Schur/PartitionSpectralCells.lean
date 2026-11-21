module
public import Schur.SpectralCellInvariant
public import Schur.PartitionBlockData
public import Schur.SubdivisionCellDepth
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton CellSubdivision
set_option backward.isDefEq.respectTransparency false

@[expose] def PartitionSpectralCells {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes : List BlockNode) (lam0 : Fin n→ℂ) (eta : ℝ) : Prop :=
  ∀ (pre : List BlockNode) (node : BlockNode) (post : List BlockNode),
    nodes=pre++node::post → 1 < node.order →
    ∀ C : Matrix (Fin node.order) (Fin node.order) ℂ,
      extractBlockValue S (pre.map BlockNode.order).sum node.order=some C →
      SpectralCellInvariant C node.cell lam0 eta

theorem initialState_spectralCells {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (lam0 : Fin n→ℂ) (eta alphaX alphaY : ℝ) (start used : ℕ)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1) (hnorm : ∀ i,‖lam0 i‖ ≤ 2) :
    PartitionSpectralCells (initialState M0 alphaX alphaY start used).S
      (initialState M0 alphaX alphaY start used).nodes lam0 eta := by
  intro pre node post hparts hlarge C hC
  have hmem : node ∈ (initialState M0 alphaX alphaY start used).nodes := by
    rw [hparts]
    simp
  have hn : node=⟨n,rootCell alphaX alphaY⟩ := by
    simpa only [initialState,List.mem_singleton] using hmem
  have hcell : node.cell=rootCell alphaX alphaY := congrArg BlockNode.cell hn
  rw [hcell]
  exact root_spectralCellInvariant C lam0 eta alphaX alphaY hx hy hnorm

theorem partitionSpectralCells_force_scalar {n : ℕ} (hn : 0 < n)
    (nodes : List BlockNode) (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam lam0 : Fin n→ℂ)
    (hmask : maskedValue nodes (similarDiagonal V lam)=similarDiagonal V lam)
    (K0 g0 eta alphaX alphaY : ℝ) (hK0 : 1 ≤ K0) (hg0 : 0 < g0)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*K0)
    (hlam : Function.Injective lam)
    (hgap : ∀ i j,i≠j → g0/2 ≤ ‖lam i-lam j‖)
    (hgap0 : ∀ i j,i≠j → g0 ≤ ‖lam0 i-lam0 j‖)
    (hmatch : ∀ i,‖lam i-lam0 i‖ ≤ eta/4)
    (hCells : PartitionSpectralCells (similarDiagonal V lam) nodes lam0 eta)
    (H : ℕ) (hDepth : CellDepth (rootCell alphaX alphaY) (2*H) nodes)
    (hsize : 8/(2:ℝ)^H ≤ g0/4) : allScalar nodes=true := by
  apply (allScalar_iff nodes).mpr
  intro node hnode
  by_contra hne
  have hm := hpos node hnode
  have hlarge : 1 < node.order := by omega
  have hdecompose : ∀ L : List BlockNode,node ∈ L →
      ∃ pre post : List BlockNode,L=pre++node::post := by
    intro L
    induction L with
    | nil => simp
    | cons first rest ih =>
      intro hm
      rcases List.mem_cons.mp hm with hfirst|hrest
      · subst first
        exact ⟨[],rest,rfl⟩
      · obtain ⟨pre,post,hparts⟩ := ih hrest
        refine ⟨first::pre,post,?_⟩
        rw [hparts]
        rfl
  obtain ⟨pre,post,hparts⟩ := hdecompose nodes hnode
  have hs : ((pre++node::post).map BlockNode.order).sum=n := by rw [← hparts]; exact hsum
  have hmask' : maskedValue (pre++node::post) (similarDiagonal V lam)=similarDiagonal V lam := by
    rw [← hparts]
    exact hmask
  obtain ⟨U,nu,labels,hC,hCond,hInjective,hLabels,hNear,hGap⟩ :=
    current_partition_block_data hn pre post node hs hm V lam lam0 hmask'
      K0 g0 eta hK0 hV hlam hgap hmatch
  let C := (similarDiagonal V lam).submatrix
    (blockEmbedding n (pre.map BlockNode.order).sum node.order (partition_extract_bound pre post node n hs))
    (blockEmbedding n (pre.map BlockNode.order).sum node.order (partition_extract_bound pre post node n hs))
  have hDiag : C=similarDiagonal U nu := hC
  have hExtract : extractBlockValue (similarDiagonal V lam) (pre.map BlockNode.order).sum node.order=some C :=
    extractBlockValue_eq _ _ _ _
  have hCell := hCells pre node post hparts hlarge C hExtract
  have hCellDiag : SpectralCellInvariant (similarDiagonal U nu) node.cell lam0 eta := by
    rw [← hDiag]
    exact hCell
  have hInside := spectralCellInvariant_labels U nu node.cell lam0 labels eta hCellDiag hNear
  obtain ⟨choices,hPath⟩ := hDepth node hnode hlarge
  have hsmall := levelPath_surviving_scalar alphaX alphaY choices H lam0 labels hInjective g0 hg0 hgap0
    (by intro j; rw [← hPath]; exact hInside j) hsize
  omega
end SchurFormal.SubdivisionValue
