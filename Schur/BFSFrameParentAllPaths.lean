module
public import Schur.BFSLevelFrameControl
public import Schur.BFSRankController
public import Schur.BFSMarkerPartition
public import Schur.BFSLevelRankMemory
public import Schur.BFSLoopLayout
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Arbitrary decoded ranks update the physical order/marker partition and
advance. This statement makes no assumption about the computed basis or cut. -/
theorem frame_parent_all_paths {inputOrder cap n : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : FairBitTape cap) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (ptr : SweepBuffers) (pre rest : List BlockNode) (node : BlockNode)
    (rank : Fin (node.order+1))
    (partition : MarkerPartition s.memory n ptr.markers (pre++node::rest))
    (layout : SweepLayout ptr n)
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 4=s.naturals 3+node.order) (hOrder : s.naturals 5=node.order)
    (hRank : s.naturals 6=rank.val) (hFrame : s.naturals 10=ptr.frame)
    (hMarker : s.naturals 11=ptr.markers) (hCells : s.naturals 13=ptr.cells)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hone : realValue (s.reals 9)≠0) :
    let T:=(20*node.order+4)*node.order+19+rankReturnSteps node.order rank.val
    let f:=runFrom (levelProgram k) A tape s T
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 3+node.order ∧
      f.naturals 8=s.naturals 8+(if 0<rank.val ∧ rank.val<node.order then 1 else 0) ∧
      f.naturals 7=s.naturals 7 ∧ SweepControlFrame k s f ∧
      MarkerPartition f.memory n ptr.markers (pre++splitChildren node horizontal rank++rest) ∧
      ∀i,i≠SweepBuffer.frame → i≠.cells → i≠.markers → ∀a,InSweepBuffer ptr n i a → f.memory a=s.memory a := by
  rcases node with ⟨m,cell⟩
  change s.naturals 5=m at hOrder
  subst m
  let node : BlockNode:=⟨s.naturals 5,cell⟩
  have hOrder:s.naturals 5=node.order:=rfl
  change MarkerPartition s.memory n ptr.markers (pre++node::rest) at partition
  let T1:=(20*s.naturals 5+4)*s.naturals 5+19
  let g:=runFrom (levelProgram k) A tape s T1
  let u:=projectState (copyEmbedding k).toRegisterEmbedding 0 (frameSetupAfter k s)
  let c:=FrameStorage.frameCopyConfig n node.order (s.naturals 15) ptr.frame (s.naturals 3)
  obtain ⟨gpc,gs,gm,gp,gb,gn,gr,_⟩:=frame_to_cut k A tape s hpc hs hz h1 h2
  have parent:=MarkerPartition.parent_bound s.memory n ptr.markers pre rest node partition
  have hm:0<node.order:=parent.1
  have hbound:s.naturals 3+node.order≤n:=by rw [hStart];exact parent.2
  have gMemory : g.memory=(copyAfter u c).memory:=by simpa only [hn,hFrame] using gm
  have low (j : ℕ) (hj : j<24) :
      g.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩:=by
    apply gn _ (Or.inl (by change j<32;omega))
    intro heq;have hv:=congrArg Fin.val heq;change j=24 at hv;omega
  have copyProtected (i : SweepBuffer) (hi : i≠.frame) (a : ℕ) (ha : InSweepBuffer ptr n i a) :
      g.memory a=s.memory a:=by
    rw [gMemory]
    exact layout.frameCopy_protected u node.order (s.naturals 15) (s.naturals 3) hbound i hi a ha
  have gPartition : MarkerPartition g.memory n ptr.markers (pre++node::rest):=by
    apply MarkerPartition.memory_frame s.memory g.memory n ptr.markers (pre++node::rest) partition
    intro i hi
    exact copyProtected .markers (by decide) _ (by
      change ptr.markers≤ptr.markers+i ∧ ptr.markers+i<ptr.markers+(n+1);omega)
  have gStart:g.naturals 3=(pre.map BlockNode.order).sum:=(low 3 (by decide)).trans hStart
  have gOrder:g.naturals 5=node.order:=(low 5 (by decide)).trans hOrder
  have gRank:g.naturals 6=rank.val:=(low 6 (by decide)).trans hRank
  have gMarker:g.naturals 11=ptr.markers:=(low 11 (by decide)).trans hMarker
  have gCells:g.naturals 13=ptr.cells:=(low 13 (by decide)).trans hCells
  have gHor:g.naturals 22=if horizontal then 1 else 0:=(low 22 (by decide)).trans hh
  have gZero:g.naturals 30=0:=by
    rw [gn 30 (Or.inl (by change 30<32;decide)) (by intro e;have hv:=congrArg Fin.val e;change (30:ℕ)=24 at hv;omega)];exact hz
  have gOne:g.naturals 31=1:=by
    rw [gn 31 (Or.inl (by change 31<32;decide)) (by intro e;have hv:=congrArg Fin.val e;change (31:ℕ)=24 at hv;omega)];exact h1
  have gTwo:g.naturals 29=2:=by
    rw [gn 29 (Or.inl (by change 29<32;decide)) (by intro e;have hv:=congrArg Fin.val e;change (29:ℕ)=24 at hv;omega)];exact h2
  have rankBound:g.naturals 6≤g.naturals 5:=by rw [gRank,gOrder];exact Nat.le_of_lt_succ rank.isLt
  have fields:=rank_return_fields k A tape g horizontal gpc gs gHor rankBound gZero gOne gTwo
  rw [gOrder,gRank] at fields
  let T2:=rankReturnSteps node.order rank.val
  let f:=runFrom (levelProgram k) A tape g T2
  have sep:=layout.disjoint .cells .markers (by decide)
  have markers:=rank_return_marker_partition k A tape g horizontal n ptr.markers ptr.cells pre rest node rank
    hm parent.2 gpc gs gHor gStart gOrder gRank gMarker gCells gZero gOne gTwo
    (by change ptr.cells+4*n≤ptr.markers ∨ ptr.markers+(n+1)≤ptr.cells at sep;omega)
    (by rw [gr 9 (Or.inl (by change 9<16;decide))];exact hone) gPartition.markers
  have refined:=MarkerPartition.refined g.memory f.memory n ptr.markers pre rest node horizontal rank gPartition markers
  have outside:=rank_return_memory_outside k A tape g horizontal n node.order (s.naturals 3) ptr.cells ptr.markers
    rank hm hbound gpc gs gHor (low 3 (by decide)) gOrder gRank gCells gMarker gZero gOne gTwo
  have frames:=frame_parent_register_frames k A tape s horizontal hpc hs hh
    (by rw [hRank];exact Nat.le_of_lt_succ rank.isLt) hz h1 h2
  rw [hOrder,hRank] at frames
  have execution : runFrom (levelProgram k) A tape s
      ((20*node.order+4)*node.order+19+rankReturnSteps node.order rank.val)=f:=by
    exact Operational.runFrom_add A tape s T1 T2
  dsimp only at frames
  rw [execution] at frames
  dsimp only
  rw [execution]
  refine ⟨fields.1,fields.2.1,fields.2.2.1.trans gp,fields.2.2.2.1.trans gb,?_,?_,?_,
    ⟨fields.2.1,fields.2.2.1.trans gp,frames.1,frames.2.1⟩,refined,?_⟩
  · exact fields.2.2.2.2.1.trans ((low 4 (by decide)).trans hStop)
  · exact fields.2.2.2.2.2.1.trans
      (congrArg (fun x=>x+(if 0<rank.val ∧ rank.val<node.order then 1 else 0)) (low 8 (by decide)))
  · exact fields.2.2.2.2.2.2.1.trans (low 7 (by decide))
  · intro i hframe hcells hmarkers a ha
    exact (outside a (layout.outside .cells i (Ne.symm hcells) a ha)
      (by have hh:=layout.outside .markers i (Ne.symm hmarkers) a ha
          change a<ptr.markers ∨ ptr.markers+(n+1)≤a at hh;omega)).trans
      (copyProtected i hframe a ha)

#print axioms frame_parent_all_paths
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
