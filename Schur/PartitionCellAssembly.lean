module
public import Schur.PartitionSpectralCells
public import Schur.SplitChildCases
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def BlockSpectralCells {n m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (nodes : List BlockNode) (lam0 : Fin n→ℂ) (eta : ℝ) : Prop :=
  ∀ pre node post,nodes=pre++node::post → 1 < node.order →
    ∀ C : Matrix (Fin node.order) (Fin node.order) ℂ,
      extractBlockValue A (pre.map BlockNode.order).sum node.order=some C →
      SpectralCellInvariant C node.cell lam0 eta

theorem extractBlockValue_whole {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    extractBlockValue A 0 m=some A := by
  rw [extractBlockValue_eq A 0 m (by omega)]
  congr 1
  ext i j
  have hi : blockEmbedding m 0 m (by omega) i=i := by apply Fin.ext; simp [blockEmbedding]
  have hj : blockEmbedding m 0 m (by omega) j=j := by apply Fin.ext; simp [blockEmbedding]
  simp only [Matrix.submatrix_apply,hi,hj]

theorem extractBlockValue_prefix (r s : ℕ) (A : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) :
    extractBlockValue A 0 r=some (A.submatrix (Fin.castAdd s) (Fin.castAdd s)) := by
  rw [extractBlockValue_eq A 0 r (by omega)]
  congr 1
  ext i j
  have hi : blockEmbedding (r+s) 0 r (by omega) i=Fin.castAdd s i := by apply Fin.ext; simp [blockEmbedding]
  have hj : blockEmbedding (r+s) 0 r (by omega) j=Fin.castAdd s j := by apply Fin.ext; simp [blockEmbedding]
  simp only [Matrix.submatrix_apply,hi,hj]

theorem extractBlockValue_suffix (r s : ℕ) (A : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) :
    extractBlockValue A r s=some (A.submatrix (Fin.natAdd r) (Fin.natAdd r)) := by
  rw [extractBlockValue_eq A r s (by omega)]
  congr 1

theorem blockSpectralCells_singleton {n m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (cell : CellSubdivision.Cell) (lam0 : Fin n→ℂ) (eta : ℝ)
    (h : SpectralCellInvariant A cell lam0 eta) :
    BlockSpectralCells A [⟨m,cell⟩] lam0 eta := by
  intro pre node post hparts hlarge C hC
  obtain ⟨hp,hn,hq⟩ := singleton_prefix_position ⟨m,cell⟩ node pre post hparts
  subst pre
  subst node
  have hC' : extractBlockValue A 0 m=some C := hC
  rw [extractBlockValue_whole] at hC'
  cases Option.some.inj hC'
  exact h

theorem blockSpectralCells_pair {n r s : ℕ} (A : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (leftCell rightCell : CellSubdivision.Cell) (lam0 : Fin n→ℂ) (eta : ℝ)
    (hl : SpectralCellInvariant (A.submatrix (Fin.castAdd s) (Fin.castAdd s)) leftCell lam0 eta)
    (hr : SpectralCellInvariant (A.submatrix (Fin.natAdd r) (Fin.natAdd r)) rightCell lam0 eta) :
    BlockSpectralCells A [⟨r,leftCell⟩,⟨s,rightCell⟩] lam0 eta := by
  intro pre node post hparts hlarge C hC
  rcases double_prefix_position ⟨r,leftCell⟩ ⟨s,rightCell⟩ node pre post hparts with
      ⟨hp,hn,hq⟩|⟨hp,hn,hq⟩
  · subst pre
    subst node
    have hC' : extractBlockValue A 0 r=some C := hC
    rw [extractBlockValue_prefix] at hC'
    cases Option.some.inj hC'
    exact hl
  · subst pre
    subst node
    have hC' : extractBlockValue A r s=some C := by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using hC
    rw [extractBlockValue_suffix] at hC'
    cases Option.some.inj hC'
    exact hr
end SchurFormal.SubdivisionValue
