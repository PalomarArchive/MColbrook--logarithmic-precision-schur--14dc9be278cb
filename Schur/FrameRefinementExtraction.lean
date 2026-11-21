module
public import Schur.PartitionBlockData
public import Schur.ChildPerturbationValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem Placed_append_start (pre post : List FrameData) (frame : FrameData) (offset : ℕ)
    (hp : Placed offset (pre++frame::post)) :
    frame.start=offset+(pre.map (fun f => f.oldNode.order)).sum := by
  induction pre generalizing offset with
  | nil =>
    cases hp with
    | cons hs ht => simpa using hs
  | cons first pre ih =>
    cases hp with
    | cons hs ht =>
      have hh := ih (offset+first.oldNode.order) ht
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using hh

theorem validChildren_sum (frames : List FrameData) (hv : ValidFrameChildren frames) :
    ((frames.flatMap FrameData.children).map BlockNode.order).sum=
      (frames.map (fun f => f.oldNode.order)).sum := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    have hh := hv frame (by simp)
    have ht : ValidFrameChildren rest := fun f hf => hv f (by simp [hf])
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,hh,ih ht]

theorem refined_prefix_start (pre post : List FrameData) (frame : FrameData)
    (hp : Placed 0 (pre++frame::post)) (hv : ValidFrameChildren (pre++frame::post))
    (localPre : List BlockNode) :
    (((pre.flatMap FrameData.children)++localPre).map BlockNode.order).sum=
      frame.start+(localPre.map BlockNode.order).sum := by
  have hvpre : ValidFrameChildren pre := fun f hf => hv f (by simp [hf])
  rw [List.map_append,List.sum_append,validChildren_sum pre hvpre]
  have hs := Placed_append_start pre post frame 0 hp
  simpa only [Nat.zero_add,hs]

theorem blockEmbedding_nested (n start m localStart r : ℕ)
    (hout : start+m ≤ n) (hin : localStart+r ≤ m)
    (i : Fin r) :
    blockEmbedding n start m hout (blockEmbedding m localStart r hin i)=
      blockEmbedding n (start+localStart) r (by omega) i := by
  apply Fin.ext
  change start+(localStart+i.val)=start+localStart+i.val
  omega

theorem nested_submatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (start m localStart r : ℕ) (hout : start+m ≤ n) (hin : localStart+r ≤ m) :
    (A.submatrix (blockEmbedding n start m hout) (blockEmbedding n start m hout)).submatrix
      (blockEmbedding m localStart r hin) (blockEmbedding m localStart r hin)=
      A.submatrix (blockEmbedding n (start+localStart) r (by omega))
        (blockEmbedding n (start+localStart) r (by omega)) := by
  ext i j
  exact congrArg₂ A (blockEmbedding_nested n start m localStart r hout hin i)
    (blockEmbedding_nested n start m localStart r hout hin j)

theorem maskedValue_parent_extract {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (hv : ValidFrameChildren frames) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin frames.length) (hbound : (frames.get i).start+(frames.get i).oldNode.order ≤ n) :
    (maskedValue (frames.flatMap FrameData.children) A).submatrix
      (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound)
      (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound)=
      maskedValue (frames.get i).children (A.submatrix
        (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound)
        (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hbound)) := by
  have hh := maskedValue_local_block frames hsum hp hv A i
  change frameDiagonalBlock frames hsum (maskedValue (frames.flatMap FrameData.children) A) i=
    maskedValue (frames.get i).children (frameDiagonalBlock frames hsum A i) at hh
  rw [frameDiagonalBlock_eq_extract frames hsum hp _ i hbound,
    frameDiagonalBlock_eq_extract frames hsum hp A i hbound] at hh
  exact hh
end SchurFormal.SubdivisionValue
