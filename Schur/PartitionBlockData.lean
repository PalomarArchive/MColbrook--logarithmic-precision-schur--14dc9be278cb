module
public import Schur.PartitionFrames
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton
set_option backward.isDefEq.respectTransparency false

theorem partitionFrames_append (pre post : List BlockNode) (offset : ℕ) :
    partitionFrames (pre++post) offset=
      partitionFrames pre offset++partitionFrames post (offset+(pre.map BlockNode.order).sum) := by
  induction pre generalizing offset with
  | nil => simp [partitionFrames]
  | cons node pre ih =>
    change ⟨offset,node,1,[node]⟩::partitionFrames (pre++post) (offset+node.order)=
      ⟨offset,node,1,[node]⟩::(partitionFrames pre (offset+node.order)++
        partitionFrames post (offset+(node.order+(pre.map BlockNode.order).sum)))
    apply congrArg (List.cons (⟨offset,node,1,[node]⟩ : FrameData))
    simpa only [Nat.add_assoc] using ih (offset+node.order)

theorem partitionFrames_at_prefix (pre post : List BlockNode) (node : BlockNode) :
    ∃ i : Fin (partitionFrames (pre++node::post) 0).length,
      (partitionFrames (pre++node::post) 0).get i=
        ⟨(pre.map BlockNode.order).sum,node,1,[node]⟩ := by
  apply List.mem_iff_get.mp
  rw [partitionFrames_append]
  simp [partitionFrames]

theorem partition_extract_bound (pre post : List BlockNode) (node : BlockNode) (n : ℕ)
    (hs : ((pre++node::post).map BlockNode.order).sum=n) :
    (pre.map BlockNode.order).sum+node.order ≤ n := by
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hs
  omega

theorem current_partition_block_data {n : ℕ} (hn : 0 < n)
    (pre post : List BlockNode) (node : BlockNode)
    (hs : ((pre++node::post).map BlockNode.order).sum=n) (hm : 0 < node.order)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam lam0 : Fin n→ℂ)
    (hmask : maskedValue (pre++node::post) (similarDiagonal V lam)=similarDiagonal V lam)
    (K0 g0 eta : ℝ) (hK0 : 1 ≤ K0)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*K0)
    (hlam : Function.Injective lam)
    (hgap : ∀ i j,i≠j → g0/2 ≤ ‖lam i-lam j‖)
    (hmatch : ∀ i,‖lam i-lam0 i‖ ≤ eta/4) :
    ∃ (U : (Matrix (Fin node.order) (Fin node.order) ℂ)ˣ)
      (nu : Fin node.order→ℂ) (labels : Fin node.order→Fin n),
      (similarDiagonal V lam).submatrix
        (blockEmbedding n (pre.map BlockNode.order).sum node.order (partition_extract_bound pre post node n hs))
        (blockEmbedding n (pre.map BlockNode.order).sum node.order (partition_extract_bound pre post node n hs))=
        similarDiagonal U nu ∧
      spectralNorm (U : Matrix (Fin node.order) (Fin node.order) ℂ)*
        spectralNorm ((U : Matrix (Fin node.order) (Fin node.order) ℂ)⁻¹) ≤ 3*(n : ℝ)*K0 ∧
      Function.Injective labels ∧ (∀ j,nu j=lam (labels j)) ∧
      (∀ j,‖nu j-lam0 (labels j)‖ ≤ eta/4) ∧
      (∀ j k,j≠k → g0/2 ≤ ‖nu j-nu k‖) := by
  let frames := partitionFrames (pre++node::post) 0
  have hsum : (frames.map (fun f => f.oldNode.order)).sum=n :=
    (partitionFrames_order_sum (pre++node::post) 0).trans hs
  obtain ⟨i,hi⟩ := partitionFrames_at_prefix pre post node
  change frames.get i=⟨(pre.map BlockNode.order).sum,node,1,[node]⟩ at hi
  have hpos : 0 < frameSize frames i := by change 0 < (frames.get i).oldNode.order; rw [hi]; exact hm
  have hmask' : maskedValue (frames.map FrameData.oldNode) (similarDiagonal V lam)=similarDiagonal V lam := by
    rw [partitionFrames_oldNodes]
    exact hmask
  have data := current_frame_spectral_data hn frames hsum (partitionFrames_placed _ 0)
    V lam lam0 hmask' K0 g0 eta hK0 hV hlam hgap hmatch i hpos
  have hbound : (frames.get i).start+(frames.get i).oldNode.order ≤ n := by
    rw [hi]
    exact partition_extract_bound pre post node n hs
  have hblock := frameDiagonalBlock_eq_extract frames hsum (partitionFrames_placed _ 0)
    (similarDiagonal V lam) i hbound
  rw [hblock] at data
  have horder : (frames.get i).oldNode.order=node.order := congrArg (fun f : FrameData => f.oldNode.order) hi
  have hstart : (frames.get i).start=(pre.map BlockNode.order).sum := congrArg FrameData.start hi
  let P (order begin : ℕ) (hb : begin+order ≤ n) : Prop :=
    ∃ (U : (Matrix (Fin order) (Fin order) ℂ)ˣ)
      (nu : Fin order→ℂ) (labels : Fin order→Fin n),
      (similarDiagonal V lam).submatrix
        (blockEmbedding n begin order hb)
        (blockEmbedding n begin order hb)=
        similarDiagonal U nu ∧
      spectralNorm (U : Matrix (Fin order) (Fin order) ℂ)*
        spectralNorm ((U : Matrix (Fin order) (Fin order) ℂ)⁻¹) ≤ 3*(n : ℝ)*K0 ∧
      Function.Injective labels ∧ (∀ j,nu j=lam (labels j)) ∧
      (∀ j,‖nu j-lam0 (labels j)‖ ≤ eta/4) ∧
      (∀ j k,j≠k → g0/2 ≤ ‖nu j-nu k‖)
  have hd : P (frames.get i).oldNode.order (frames.get i).start hbound := data
  have transfer (order begin : ℕ) (hb : begin+order ≤ n)
      (ho : order=node.order) (hb0 : begin=(pre.map BlockNode.order).sum)
      (hdata : P order begin hb) :
      P node.order (pre.map BlockNode.order).sum (partition_extract_bound pre post node n hs) := by
    subst order
    subst begin
    exact hdata
  exact transfer _ _ hbound horder hstart hd
end SchurFormal.SubdivisionValue
