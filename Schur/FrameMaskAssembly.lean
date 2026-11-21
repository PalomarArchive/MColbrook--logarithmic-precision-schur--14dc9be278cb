module
public import Schur.PartitionMaskValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem rowBlockStart_old_at {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames) :
    ∀ (i : Fin frames.length) (r : ℕ) (hr : r < frameSize frames i),
      rowBlockStart (frames.map FrameData.oldNode) offset ((frames.get i).start+r)=
        some (frames.get i).start := by
  induction hp with
  | nil offset => intro i; exact Fin.elim0 i
  | @cons offset frame rest hs ht ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro r hr
      simp only [frameSize,List.get_cons_zero] at hr ⊢
      rw [List.map_cons,rowBlockStart,ite_eq_left (by omega)]
      rw [hs]
    · intro r hr
      have hget : (frame::rest).get i.succ=rest.get i := rfl
      simp only [frameSize,hget] at hr ⊢
      have hlo := Placed_start_le ht (rest.get i) (List.get_mem rest i)
      rw [List.map_cons,rowBlockStart,ite_eq_right (by omega)]
      exact ih i r hr

theorem frameIndex_outside {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (i j : Fin frames.length) (c : Fin (frameSize frames j)) (hij : i≠j) :
    ¬((frames.get i).start ≤ (frameIndexEquiv frames hsum ⟨j,c⟩).val ∧
      (frameIndexEquiv frames hsum ⟨j,c⟩).val < (frames.get i).start+frameSize frames i) := by
  intro hcol
  let z : Fin (frameSize frames i) :=
    ⟨(frameIndexEquiv frames hsum ⟨j,c⟩).val-(frames.get i).start,by omega⟩
  have hm : frameIndexEquiv frames hsum ⟨i,z⟩=frameIndexEquiv frames hsum ⟨j,c⟩ := by
    apply Fin.ext
    rw [frameIndexEquiv_val frames hsum hp]
    change (frames.get i).start+z.val=(frameIndexEquiv frames hsum ⟨j,c⟩).val
    rw [show z.val=(frameIndexEquiv frames hsum ⟨j,c⟩).val-(frames.get i).start by rfl]
    omega
  exact hij (congrArg Sigma.fst ((frameIndexEquiv frames hsum).injective hm))

theorem maskedValue_parent_lower_zero {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : maskedValue (frames.map FrameData.oldNode) A=A)
    (i : Fin frames.length) (r : Fin (frameSize frames i)) (j : Fin n)
    (hji : j.val < (frames.get i).start) :
    A (frameIndexEquiv frames hsum ⟨i,r⟩) j=0 := by
  have hm := congrArg (fun T : Matrix (Fin n) (Fin n) ℂ =>
    T (frameIndexEquiv frames hsum ⟨i,r⟩) j) hA
  rw [maskedValue,frameIndexEquiv_val frames hsum hp,rowBlockStart_old_at hp i r.val r.isLt] at hm
  simpa only [ite_eq_left hji] using hm.symm

theorem maskedValue_off_block {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : maskedValue (frames.map FrameData.oldNode) A=A)
    (i j : Fin frames.length) (r : Fin (frameSize frames i)) (c : Fin (frameSize frames j))
    (hij : i≠j) :
    maskedValue (frames.flatMap FrameData.children) A
      (frameIndexEquiv frames hsum ⟨i,r⟩) (frameIndexEquiv frames hsum ⟨j,c⟩)=
      A (frameIndexEquiv frames hsum ⟨i,r⟩) (frameIndexEquiv frames hsum ⟨j,c⟩) := by
  have hvr := hv (frames.get i) (List.get_mem frames i)
  obtain ⟨start,hstart⟩ := rowBlockStart_exists (frames.get i).children 0 r.val
    (Nat.zero_le _) (by simpa only [Nat.zero_add,hvr,frameSize] using r.isLt)
  have hb := rowBlockStart_some_bounds (frames.get i).children 0 r.val start hstart
  have hout := frameIndex_outside frames hsum hp i j c hij
  have hi := frameIndexEquiv_val frames hsum hp ⟨i,r⟩
  have hrow := rowBlockStart_flatMap_at hp hv i r.val r.isLt
  unfold maskedValue
  rw [hi,hrow,hstart,Option.map_some]
  change (if (frameIndexEquiv frames hsum ⟨j,c⟩).val < (frames.get i).start+start then 0
    else A (frameIndexEquiv frames hsum ⟨i,r⟩) (frameIndexEquiv frames hsum ⟨j,c⟩))=_
  by_cases hji : (frameIndexEquiv frames hsum ⟨j,c⟩).val < (frames.get i).start+start
  · rw [ite_eq_left hji]
    have hparent : (frameIndexEquiv frames hsum ⟨j,c⟩).val < (frames.get i).start := by
      have hr := r.isLt
      omega
    exact (maskedValue_parent_lower_zero frames hsum hp A hA i r _ hparent).symm
  · rw [ite_eq_right hji]

@[expose] noncomputable def frameDiagonalBlock {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin frames.length) :
    Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ :=
  A.submatrix (fun r => frameIndexEquiv frames hsum ⟨i,r⟩)
    (fun c => frameIndexEquiv frames hsum ⟨i,c⟩)

theorem maskedValue_difference_assembled {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : maskedValue (frames.map FrameData.oldNode) A=A) :
    maskedValue (frames.flatMap FrameData.children) A-A=
      BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum)
        (fun i => maskedValue (frames.get i).children (frameDiagonalBlock frames hsum A i)-
          frameDiagonalBlock frames hsum A i) := by
  let e := frameIndexEquiv frames hsum
  ext a b
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective b
  dsimp only [e]
  simp only [Matrix.sub_apply,BlockAssembly.assembledBlocks,Matrix.reindex_apply,Equiv.symm_apply_apply]
  by_cases hij : i=j
  · subst j
    have hm := congrArg (fun T : Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ =>
      T r c) (maskedValue_local_block frames hsum hp hv A i)
    simpa [e,Matrix.blockDiagonal',frameDiagonalBlock,Matrix.submatrix_apply] using
      congrArg (fun z : ℂ => z-A (e ⟨i,r⟩) (e ⟨i,c⟩)) hm
  · rw [maskedValue_off_block frames hsum hp hv A hA i j r c hij,sub_self]
    simp [Matrix.blockDiagonal',hij]

theorem maskedValue_difference_norm {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : maskedValue (frames.map FrameData.oldNode) A=A)
    (M : ℝ) (hM : 0 ≤ M)
    (hlocal : ∀ i,spectralNorm (maskedValue (frames.get i).children
      (frameDiagonalBlock frames hsum A i)-frameDiagonalBlock frames hsum A i) ≤ M) :
    spectralNorm (maskedValue (frames.flatMap FrameData.children) A-A) ≤ M := by
  rw [maskedValue_difference_assembled frames hsum hp hv A hA]
  exact BlockAssembly.assembledBlocks_spectralNorm_le (frameSize frames) _ _ M hM hlocal
end SchurFormal.SubdivisionValue
