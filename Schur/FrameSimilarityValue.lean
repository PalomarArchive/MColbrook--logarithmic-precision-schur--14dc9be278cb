module
public import Schur.FrameMaskAssembly
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem blockDiagonal_similarity_entry {l : ℕ} (m : Fin l→ℕ)
    (Z : ∀ i,Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (S : Matrix (Σ i,Fin (m i)) (Σ i,Fin (m i)) ℂ)
    (i j : Fin l) (r : Fin (m i)) (c : Fin (m j)) :
    ((Matrix.blockDiagonal' Z).conjTranspose*S*Matrix.blockDiagonal' Z) ⟨i,r⟩ ⟨j,c⟩=
      ((Z i).conjTranspose*(S.submatrix (Sigma.mk i) (Sigma.mk j))*Z j) r c := by
  rw [Matrix.blockDiagonal'_conjTranspose]
  simp [Matrix.mul_apply,Fintype.sum_sigma,Matrix.blockDiagonal']

theorem reindex_similarity {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α≃β) (Z S : Matrix α α ℂ) :
    Matrix.reindex e e (Z.conjTranspose*S*Z)=
      (Matrix.reindex e e Z).conjTranspose*(Matrix.reindex e e S)*(Matrix.reindex e e Z) := by
  let f := BlockAssembly.reindexStarAlgEquiv e
  exact map_mul f (Z.conjTranspose*S) Z |>.trans
    (by rw [map_mul]; rfl)

theorem frame_similarity_entry {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (Z : ∀ i : Fin frames.length,
      Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin frames.length) (r : Fin (frameSize frames i)) (c : Fin (frameSize frames j)) :
    let U := BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z
    (U.conjTranspose*S*U) (frameIndexEquiv frames hsum ⟨i,r⟩)
      (frameIndexEquiv frames hsum ⟨j,c⟩)=
      ((Z i).conjTranspose*(S.submatrix
        (fun k => frameIndexEquiv frames hsum ⟨i,k⟩)
        (fun k => frameIndexEquiv frames hsum ⟨j,k⟩))*Z j) r c := by
  dsimp only
  let e := frameIndexEquiv frames hsum
  let S0 := Matrix.reindex e.symm e.symm S
  have hS0 : Matrix.reindex e e S0=S := by
    ext a b
    simp [S0,Matrix.reindex_apply]
  have hSim := reindex_similarity e (Matrix.blockDiagonal' Z) S0
  rw [hS0] at hSim
  change ((Matrix.reindex e e (Matrix.blockDiagonal' Z)).conjTranspose*S*
    Matrix.reindex e e (Matrix.blockDiagonal' Z)) (e ⟨i,r⟩) (e ⟨j,c⟩)=_
  rw [← hSim]
  have hsub : S0.submatrix (Sigma.mk i) (Sigma.mk j)=
      S.submatrix (fun k => e ⟨i,k⟩) (fun k => e ⟨j,k⟩) := by
    ext k l
    rfl
  have hb := blockDiagonal_similarity_entry (frameSize frames) Z S0 i j r c
  rw [hsub] at hb
  simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using hb

theorem frameDiagonalBlock_similarity {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (Z : ∀ i : Fin frames.length,
      Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (i : Fin frames.length) :
    let U := BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z
    frameDiagonalBlock frames hsum (U.conjTranspose*S*U) i=
      (Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i := by
  ext r c
  exact frame_similarity_entry frames hsum Z S i i r c

theorem frameDiagonalBlock_eq_extract {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (S : Matrix (Fin n) (Fin n) ℂ) (i : Fin frames.length)
    (hbound : (frames.get i).start+(frames.get i).oldNode.order ≤ n) :
    frameDiagonalBlock frames hsum S i=
      S.submatrix (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound)
        (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound) := by
  ext r c
  have hr : frameIndexEquiv frames hsum ⟨i,r⟩=
      blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound r := by
    apply Fin.ext
    exact frameIndexEquiv_val frames hsum hp ⟨i,r⟩
  have hc : frameIndexEquiv frames hsum ⟨i,c⟩=
      blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound c := by
    apply Fin.ext
    exact frameIndexEquiv_val frames hsum hp ⟨i,c⟩
  exact congrArg₂ S hr hc

theorem earlier_frame_columns {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (i j : Fin frames.length) (r : Fin (frameSize frames i)) (c : Fin (frameSize frames j))
    (hcol : (frameIndexEquiv frames hsum ⟨j,c⟩).val < (frames.get i).start) :
    ∀ l : Fin (frameSize frames j),
      (frameIndexEquiv frames hsum ⟨j,l⟩).val < (frames.get i).start := by
  have hij : i≠j := by
    intro he
    subst j
    have hc := frameIndexEquiv_val frames hsum hp ⟨i,c⟩
    change (frameIndexEquiv frames hsum ⟨i,c⟩).val=(frames.get i).start+c.val at hc
    omega
  let zero : Fin (frameSize frames i) := ⟨0,by have hr := r.isLt; omega⟩
  have hout := frameIndex_outside frames hsum hp j i zero (Ne.symm hij)
  have hz := frameIndexEquiv_val frames hsum hp ⟨i,zero⟩
  have hc := frameIndexEquiv_val frames hsum hp ⟨j,c⟩
  change (frameIndexEquiv frames hsum ⟨i,zero⟩).val=(frames.get i).start+zero.val at hz
  change (frameIndexEquiv frames hsum ⟨j,c⟩).val=(frames.get j).start+c.val at hc
  have hzero : zero.val=0 := rfl
  intro l
  have hl := frameIndexEquiv_val frames hsum hp ⟨j,l⟩
  change (frameIndexEquiv frames hsum ⟨j,l⟩).val=(frames.get j).start+l.val at hl
  have hll := l.isLt
  omega

theorem assembled_similarity_preserves_parent_mask {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (Z : ∀ i : Fin frames.length,
      Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : maskedValue (frames.map FrameData.oldNode) S=S) :
    let U := BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z
    maskedValue (frames.map FrameData.oldNode) (U.conjTranspose*S*U)=U.conjTranspose*S*U := by
  dsimp only
  let e := frameIndexEquiv frames hsum
  ext a b
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective b
  rw [maskedValue,frameIndexEquiv_val frames hsum hp,rowBlockStart_old_at hp i r.val r.isLt]
  change (if (e ⟨j,c⟩).val < (frames.get i).start then 0 else _)=_
  by_cases hcol : (e ⟨j,c⟩).val < (frames.get i).start
  · rw [ite_eq_left hcol,frame_similarity_entry]
    have hearlier := earlier_frame_columns frames hsum hp i j r c hcol
    have hzero : S.submatrix (fun k => e ⟨i,k⟩) (fun l => e ⟨j,l⟩)=0 := by
      ext k l
      exact maskedValue_parent_lower_zero frames hsum hp S hS i k _ (hearlier l)
    have hprod : (Z i).conjTranspose*(S.submatrix (fun k => e ⟨i,k⟩)
        (fun l => e ⟨j,l⟩))*Z j=(0 : Matrix (Fin (frameSize frames i)) (Fin (frameSize frames j)) ℂ) := by
      rw [hzero,Matrix.mul_zero,Matrix.zero_mul]
    exact (congrArg (fun T : Matrix (Fin (frameSize frames i)) (Fin (frameSize frames j)) ℂ =>
      T r c) hprod).symm
  · rw [ite_eq_right hcol]

end SchurFormal.SubdivisionValue
