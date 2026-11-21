module
public import Schur.SubdivisionPartition
public import Schur.BlockAssembly
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

abbrev frameSize (frames : List FrameData) (i : Fin frames.length) : ℕ :=
  (frames.get i).oldNode.order

@[expose] def framePrefix (frames : List FrameData) (i : Fin frames.length) : ℕ :=
  ∑ j : Fin i.val, frameSize frames (Fin.castLE (Nat.le_of_lt i.isLt) j)

theorem frameSize_sum (frames : List FrameData) :
    (∑ i,frameSize frames i)=(frames.map (fun f => f.oldNode.order)).sum := by
  have hlist : List.ofFn (frameSize frames)=frames.map (fun f => f.oldNode.order) := by
    calc
      List.ofFn (frameSize frames) = List.ofFn
          ((fun f : FrameData => f.oldNode.order) ∘ (fun i : Fin frames.length => frames[i.val])) := by
        apply congrArg List.ofFn
        funext i
        simp only [frameSize,List.get_eq_getElem,Function.comp_apply]
      _ = (List.ofFn (fun i : Fin frames.length => frames[i.val])).map (fun f => f.oldNode.order) := by
        rw [← List.map_ofFn]
      _ = _ := by rw [List.ofFn_getElem]
  rw [← List.sum_ofFn,hlist]

theorem framePrefix_cons_zero (frame : FrameData) (rest : List FrameData) :
    framePrefix (frame::rest) 0=0 := by simp [framePrefix]

theorem framePrefix_cons_succ (frame : FrameData) (rest : List FrameData) (i : Fin rest.length) :
    framePrefix (frame::rest) i.succ=frame.oldNode.order+framePrefix rest i := by
  unfold framePrefix
  change (∑ j : Fin (i.val+1),frameSize (frame::rest) (Fin.castLE (by simp only [List.length_cons]; omega) j))=
    frame.oldNode.order+∑ j : Fin i.val,frameSize rest (Fin.castLE _ j)
  rw [Fin.sum_univ_succ]
  change frame.oldNode.order+(∑ j : Fin i.val,
    frameSize (frame::rest) (Fin.castLE _ j.succ))=
      frame.oldNode.order+∑ j : Fin i.val,frameSize rest (Fin.castLE _ j)
  congr 1

theorem Placed_start_prefix {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames) :
    ∀ i : Fin frames.length, (frames.get i).start=offset+framePrefix frames i := by
  induction hp with
  | nil offset => intro i; exact Fin.elim0 i
  | @cons offset frame rest hs hr ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [List.get_cons_zero,framePrefix_cons_zero,Nat.add_zero] using hs
    · change (rest.get j).start=offset+framePrefix (frame::rest) j.succ
      rw [ih j,framePrefix_cons_succ]
      omega

theorem Placed_start_le {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames) :
    ∀ frame ∈ frames, offset≤frame.start := by
  induction hp with
  | nil offset => simp
  | @cons offset frame rest hs hr ih =>
    intro next hn
    rcases List.mem_cons.mp hn with h|h
    · subst next
      omega
    · have ht := ih next h
      omega

@[expose] def frameIndexEquiv {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) :
    (Σ i : Fin frames.length,Fin (frameSize frames i)) ≃ Fin n :=
  (finSigmaFinEquiv (n:=frameSize frames)).trans (finCongr ((frameSize_sum frames).trans hsum))

theorem frameIndexEquiv_val {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (x : Σ i : Fin frames.length,Fin (frameSize frames i)) :
    (frameIndexEquiv frames hsum x).val=(frames.get x.1).start+x.2.val := by
  change (finSigmaFinEquiv x).val=_
  rw [finSigmaFinEquiv_apply,Placed_start_prefix hp x.1]
  simp only [framePrefix,zero_add]


theorem frameEntry_at {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames) :
    ∀ (i : Fin frames.length) (r j : ℕ) (hr : r<frameSize frames i),
      frameEntry frames ((frames.get i).start+r) j =
      if h : (frames.get i).start≤j ∧ j<(frames.get i).start+frameSize frames i then
        (frames.get i).basis ⟨r,by simpa only [frameSize] using hr⟩
          ⟨j-(frames.get i).start,by simp only [frameSize] at h; omega⟩ else 0 := by
  induction hp with
  | nil offset => intro i; exact Fin.elim0 i
  | @cons offset frame rest hs hr ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro r j hrow
      simp only [frameSize,List.get_cons_zero] at hrow ⊢
      have hin : frame.start≤frame.start+r ∧ frame.start+r<frame.start+frame.oldNode.order := by omega
      rw [frameEntry,dite_eq_left hin]
      simp only [Nat.add_sub_cancel_left]
    · intro r j hrow
      have hget : (frame::rest).get i.succ=rest.get i := rfl
      simp only [frameSize,hget] at hrow ⊢
      have hlo := Placed_start_le hr (rest.get i) (List.get_mem rest i)
      have hout : ¬(frame.start≤(rest.get i).start+r ∧
          (rest.get i).start+r<frame.start+frame.oldNode.order) := by omega
      rw [frameEntry,dite_eq_right hout]
      have hi := ih i r j hrow
      simp only [frameSize] at hi
      split_ifs at hi ⊢ with hcol
      · exact hi.trans (by rfl)
      · exact hi


theorem assembleFrames_eq {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames) :
    assembleFrames n frames =
      BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum)
        (fun i => (frames.get i).basis) := by
  let e := frameIndexEquiv frames hsum
  have he (x : Σ i : Fin frames.length,Fin (frameSize frames i)) :
      (e x).val=(frames.get x.1).start+x.2.val := frameIndexEquiv_val frames hsum hp x
  ext a b
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective b
  change frameEntry frames (e ⟨i,r⟩).val (e ⟨j,c⟩).val =
    BlockAssembly.assembledBlocks (frameSize frames) e (fun i => (frames.get i).basis) (e ⟨i,r⟩) (e ⟨j,c⟩)
  rw [he ⟨i,r⟩,frameEntry_at hp i r.val _ r.isLt]
  simp only [BlockAssembly.assembledBlocks,Matrix.reindex_apply]
  by_cases hij : i=j
  · subst j
    have hc : (frames.get i).start≤(e ⟨i,c⟩).val ∧
        (e ⟨i,c⟩).val<(frames.get i).start+frameSize frames i := by
      rw [he ⟨i,c⟩]
      change (frames.get i).start≤(frames.get i).start+c.val ∧
        (frames.get i).start+c.val<(frames.get i).start+frameSize frames i
      have hcv := c.isLt
      omega
    rw [dite_eq_left hc]
    simp [Matrix.blockDiagonal',he ⟨i,c⟩]
  · have hc : ¬((frames.get i).start≤(e ⟨j,c⟩).val ∧
        (e ⟨j,c⟩).val<(frames.get i).start+frameSize frames i) := by
      intro hcol
      let z : Fin (frameSize frames i) :=
        ⟨(e ⟨j,c⟩).val-(frames.get i).start,by omega⟩
      have hm : e ⟨i,z⟩=e ⟨j,c⟩ := by
        apply Fin.ext
        rw [he ⟨i,z⟩]
        change (frames.get i).start+z.val=(e ⟨j,c⟩).val
        rw [show z.val=(e ⟨j,c⟩).val-(frames.get i).start by rfl]
        omega
      exact hij (congrArg Sigma.fst (e.injective hm))
    rw [dite_eq_right hc]
    simp [Matrix.blockDiagonal',hij]



theorem frameSize_le {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (i : Fin frames.length) :
    frameSize frames i≤n := by
  have hm : frameSize frames i ∈ frames.map (fun f => f.oldNode.order) :=
    List.mem_map.mpr ⟨frames.get i,List.get_mem frames i,rfl⟩
  exact (PartitionRefinement.member_le_sum _ _ hm).trans_eq hsum

theorem assembleFrames_norm_le {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (M : ℝ) (hM : 0≤M) (hlocal : ∀ i : Fin frames.length,
      spectralNorm (frames.get i).basis≤M) :
    spectralNorm (assembleFrames n frames)≤M := by
  rw [assembleFrames_eq frames hsum hp]
  exact BlockAssembly.assembledBlocks_spectralNorm_le (frameSize frames) _ _ M hM hlocal

theorem assembleFrames_common_error {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (Z : ∀ i : Fin frames.length,Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (u : ℝ) (hu : 0≤u) (hlocal : ∀ i, spectralNorm ((frames.get i).basis-Z i)≤
      (2 : ℝ)^20*(frameSize frames i : ℝ)^6*u) :
    spectralNorm (assembleFrames n frames-
      BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z)≤
      (2 : ℝ)^20*(n : ℝ)^6*u := by
  rw [assembleFrames_eq frames hsum hp]
  exact BlockAssembly.assembled_kernel_error (frameSize frames) _ Z _ u hu
    (frameSize_le frames hsum) hlocal

theorem assembleFrames_close_unitary {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (Z : ∀ i : Fin frames.length,Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (hZ : ∀ i, Z i ∈ Matrix.unitaryGroup (Fin (frameSize frames i)) ℂ)
    (u : ℝ) (hu : 0≤u) (hlocal : ∀ i, spectralNorm ((frames.get i).basis-Z i)≤
      (2 : ℝ)^20*(frameSize frames i : ℝ)^6*u) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      spectralNorm (assembleFrames n frames-U)≤(2 : ℝ)^20*(n : ℝ)^6*u := by
  exact ⟨BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z,
    BlockAssembly.assembledBlocks_unitary (frameSize frames) _ Z hZ,
    assembleFrames_common_error frames hsum hp Z u hu hlocal⟩

theorem assembleFrames_uniform_error {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (Z : ∀ i : Fin frames.length,Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (q : ℝ) (hq : 0≤q)
    (hlocal : ∀ i,spectralNorm ((frames.get i).basis-Z i)≤q) :
    spectralNorm (assembleFrames n frames-
      BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z)≤q := by
  rw [assembleFrames_eq frames hsum hp,← BlockAssembly.assembledBlocks_sub]
  exact BlockAssembly.assembledBlocks_spectralNorm_le (frameSize frames) _ _ q hq hlocal

theorem assembleFrames_uniform_close_unitary {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (Z : ∀ i : Fin frames.length,Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)
    (hZ : ∀ i,Z i ∈ Matrix.unitaryGroup (Fin (frameSize frames i)) ℂ)
    (q : ℝ) (hq : 0≤q)
    (hlocal : ∀ i,spectralNorm ((frames.get i).basis-Z i)≤q) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ spectralNorm (assembleFrames n frames-U)≤q := by
  exact ⟨BlockAssembly.assembledBlocks (frameSize frames) (frameIndexEquiv frames hsum) Z,
    BlockAssembly.assembledBlocks_unitary (frameSize frames) _ Z hZ,
    assembleFrames_uniform_error frames hsum hp Z q hq hlocal⟩

end SchurFormal.SubdivisionValue
