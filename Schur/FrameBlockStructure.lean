module
public import Schur.FrameSimilarityValue
public import Schur.GlobalSpectralInvariant
public section
namespace SchurFormal.SubdivisionValue
open BlockCompression
set_option backward.isDefEq.respectTransparency false

theorem Placed_start_order {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames) :
    ∀ (i j : Fin frames.length),i.val < j.val →
      (frames.get i).start+frameSize frames i ≤ (frames.get j).start := by
  induction hp with
  | nil offset => intro i; exact Fin.elim0 i
  | @cons offset frame rest hs ht ih =>
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        change (0 : ℕ) < 0 at hij
        omega
      · intro _
        have hlo := Placed_start_le ht (rest.get j) (List.get_mem rest j)
        change frame.start+frame.oldNode.order ≤ (rest.get j).start
        rw [hs]
        exact hlo
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        change i.val+1 < 0 at hij
        omega
      · intro hij
        change i.val+1 < j.val+1 at hij
        exact ih i j (by omega)

@[expose] noncomputable def frameBlockIndex {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (a : Fin n) : ℕ :=
  ((frameIndexEquiv frames hsum).symm a).1.val

theorem frameBlockIndex_at {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (i : Fin frames.length) (r : Fin (frameSize frames i)) :
    frameBlockIndex frames hsum (frameIndexEquiv frames hsum ⟨i,r⟩)=i.val := by
  simp [frameBlockIndex]

theorem maskedValue_blockTriangular {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : maskedValue (frames.map FrameData.oldNode) S=S) :
    S.BlockTriangular (frameBlockIndex frames hsum) := by
  intro a b hab
  let e := frameIndexEquiv frames hsum
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective b
  have hji : j.val < i.val := by simpa only [e,frameBlockIndex_at] using hab
  have hstart := Placed_start_order hp j i hji
  have hc := frameIndexEquiv_val frames hsum hp ⟨j,c⟩
  change (e ⟨j,c⟩).val=(frames.get j).start+c.val at hc
  have hclt := c.isLt
  exact maskedValue_parent_lower_zero frames hsum hp S hS i r _ (by omega)

@[expose] noncomputable def frameFiberEquiv {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (i : Fin frames.length) :
    {a : Fin n // frameBlockIndex frames hsum a=i.val} ≃ Fin (frameSize frames i) :=
  (Equiv.ofBijective
    (fun r : Fin (frameSize frames i) =>
      (⟨frameIndexEquiv frames hsum ⟨i,r⟩,frameBlockIndex_at frames hsum i r⟩ :
        {a : Fin n // frameBlockIndex frames hsum a=i.val}))
    (by
      constructor
      · intro a b hab
        apply Fin.ext
        exact congrArg (fun x : Σ j : Fin frames.length,Fin (frameSize frames j) => x.2.val)
          ((frameIndexEquiv frames hsum).injective (congrArg Subtype.val hab))
      · intro a
        obtain ⟨⟨j,c⟩,hj⟩ := (frameIndexEquiv frames hsum).surjective a.val
        have hid : j=i := by
          apply Fin.ext
          have ha := a.property
          rw [← hj,frameBlockIndex_at] at ha
          exact ha
        subst j
        exact ⟨c,Subtype.ext hj⟩)).symm

theorem frameFiberIndex {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (i : Fin frames.length)
    (r : Fin (frameSize frames i)) :
    blockIndexEmbedding (frameFiberEquiv frames hsum i) r=
      frameIndexEquiv frames hsum ⟨i,r⟩ := rfl

theorem frame_reindexedBlock {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (S : Matrix (Fin n) (Fin n) ℂ) (i : Fin frames.length) :
    reindexedBlock (frameBlockIndex frames hsum) i.val (frameFiberEquiv frames hsum i) S=
      frameDiagonalBlock frames hsum S i := by
  ext r c
  rfl

@[expose] noncomputable def frameEmbedding {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (i : Fin frames.length) :
    Fin (frameSize frames i)↪Fin n :=
  ⟨fun r => frameIndexEquiv frames hsum ⟨i,r⟩,by
    intro a b h
    apply Fin.ext
    exact congrArg (fun x : Σ j : Fin frames.length,Fin (frameSize frames j) => x.2.val)
      ((frameIndexEquiv frames hsum).injective h)⟩

theorem frameDiagonalBlock_norm_le {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (S : Matrix (Fin n) (Fin n) ℂ) (i : Fin frames.length) :
    spectralNorm (frameDiagonalBlock frames hsum S i) ≤ spectralNorm S :=
  MatrixCompression.principal_submatrix_spectralNorm_le (frameEmbedding frames hsum i) S

theorem current_frame_spectral_data {n : ℕ} (hn : 0 < n)
    (frames : List FrameData) (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam lam0 : Fin n→ℂ)
    (hmask : maskedValue (frames.map FrameData.oldNode) (MatrixNewton.similarDiagonal V lam)=
      MatrixNewton.similarDiagonal V lam)
    (K0 g0 eta : ℝ) (hK0 : 1 ≤ K0)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*K0)
    (hlam : Function.Injective lam)
    (hgap : ∀ i j,i≠j → g0/2 ≤ ‖lam i-lam j‖)
    (hmatch : ∀ i,‖lam i-lam0 i‖ ≤ eta/4)
    (i : Fin frames.length) (hmi : 0 < frameSize frames i) :
    ∃ (U : (Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)ˣ)
      (nu : Fin (frameSize frames i)→ℂ) (labels : Fin (frameSize frames i)→Fin n),
      frameDiagonalBlock frames hsum (MatrixNewton.similarDiagonal V lam) i=
        MatrixNewton.similarDiagonal U nu ∧
      spectralNorm (U : Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)*
        spectralNorm ((U : Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ)⁻¹)
          ≤ 3*(n : ℝ)*K0 ∧
      Function.Injective labels ∧ (∀ j,nu j=lam (labels j)) ∧
      (∀ j,‖nu j-lam0 (labels j)‖ ≤ eta/4) ∧
      (∀ j k,j≠k → g0/2 ≤ ‖nu j-nu k‖) := by
  obtain ⟨U,nu,labels,hC,hcond,hi,hlabels,hmatch',hgap'⟩ :=
    GlobalSpectralInvariant.current_block_spectral_data hn hmi (frameSize_le frames hsum i)
      V lam lam0 K0 g0 eta hK0 hV hlam hgap hmatch
      (frameBlockIndex frames hsum) i.val (frameFiberEquiv frames hsum i)
      (maskedValue_blockTriangular frames hsum hp _ hmask)
  rw [frame_reindexedBlock] at hC
  exact ⟨U,nu,labels,hC,hcond,hi,hlabels,hmatch',hgap'⟩

end SchurFormal.SubdivisionValue
