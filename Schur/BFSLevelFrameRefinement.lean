module
public import Schur.BFSLevelFrameCopy
public import Schur.BFSLevelRankMemory
public import Schur.BFSLoopLayout
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM CopyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The actual basis copy and structural rank suffix append exactly one source
frame, refine its physical children, and preserve both old global matrices. -/
theorem frame_parent_refines {inputOrder cap n : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : FairBitTape cap) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (rank : Fin (node.order+1)) (Z : Matrix (Fin node.order) (Fin node.order) ℂ)
    (rep : SweepMemory s.memory ptr S Q old frames (node::rest) offset)
    (layout : SweepLayout ptr n)
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hStart : s.naturals 3=offset)
    (hStop : s.naturals 4=offset+node.order) (hOrder : s.naturals 5=node.order)
    (hRank : s.naturals 6=rank.val) (hFrame : s.naturals 10=ptr.frame)
    (hMarker : s.naturals 11=ptr.markers) (hCells : s.naturals 13=ptr.cells)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hBasis : memoryMatrix node.order (s.naturals 15) s.memory=Z)
    (hCopy : Separated (FrameStorage.frameCopyConfig n node.order (s.naturals 15) ptr.frame offset))
    (hone : realValue (s.reals 9)≠0)
    (hcut : realValue (s.reals 5)=node.cell.midpoint horizontal) :
    ∃ T, T=(20*node.order+4)*node.order+19+rankReturnSteps node.order rank.val ∧
      T ≤ (20*node.order+4)*node.order+137 ∧
      let f := runFrom (levelProgram k) A tape s T
      let frame : FrameData := ⟨offset,node,Z,splitChildren node horizontal rank⟩
      f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=offset+node.order ∧
      f.naturals 8=s.naturals 8+(splitChildren node horizontal rank).length-1 ∧
      SweepMemory f.memory ptr S Q old (frames++[frame]) rest (offset+node.order) ∧
      CounterFrame k s f := by
  rcases node with ⟨m,cell⟩
  change s.naturals 5=m at hOrder
  subst m
  let node : BlockNode := ⟨s.naturals 5,cell⟩
  let frame : FrameData := ⟨offset,node,Z,splitChildren node horizontal rank⟩
  change SweepMemory s.memory ptr S Q old frames (node::rest) offset at rep
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory ptr S Q old frames node rest offset rep
  have hBefore := SweepMemory.frames_before s.memory ptr S Q old frames (node::rest) offset rep
  let T₁ := (20*s.naturals 5+4)*s.naturals 5+19
  let g := runFrom (levelProgram k) A tape s T₁
  let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (frameSetupAfter k s)
  let c := FrameStorage.frameCopyConfig n node.order (s.naturals 15) ptr.frame offset
  obtain ⟨gpc,gs,gm,gp,gb,gn,gr,gc⟩ := frame_to_cut k A tape s hpc hs hz h1 h2
  have gMemory : g.memory=(copyAfter u c).memory := by
    simpa only [hn,hFrame,hStart] using gm
  have uMemory : u.memory=s.memory := rfl
  have low (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32) (h24 : r≠24) :
      g.naturals r=s.naturals r := gn r (Or.inl hr) h24
  have nat (j : ℕ) (hj : j<24) : g.naturals ⟨j,by change j<256;omega⟩=
      s.naturals ⟨j,by change j<256;omega⟩ := by
    apply low _ (by change j<32;omega)
    intro heq;have hv:=congrArg Fin.val heq;change j=24 at hv;omega
  have reals (j : ℕ) (hj : j<16) : g.reals ⟨j,by change j<224;omega⟩=
      s.reals ⟨j,by change j<224;omega⟩ := gr _ (Or.inl hj)
  have copyProtected (i : SweepBuffer) (hi : i≠.frame) (a : ℕ) (ha : InSweepBuffer ptr n i a) :
      g.memory a=s.memory a := by
    rw [gMemory]
    exact (layout.frameCopy_protected u node.order (s.naturals 15) offset hEnd i hi a ha).trans
      (congrFun uMemory a)
  have gPartition : PhysicalPartition g.memory n ptr.markers ptr.cells
      (frames.flatMap FrameData.children++node::rest) := by
    apply physicalPartition_memory_frame s.memory g.memory n ptr.markers ptr.cells _ rep.partition
    intro a ha
    rcases ha with ha | ha
    · exact copyProtected .cells (by decide) a ha
    · exact copyProtected .markers (by decide) a (by
        change ptr.markers ≤ a ∧ a<ptr.markers+(n+1)
        omega)
  have gFrame : memoryMatrix n ptr.frame g.memory=assembleFrames n (frames++[frame]) := by
    rw [gMemory]
    apply copied_frame_appends u (s.naturals 15) ptr.frame frames frame hEnd hBefore hCopy
    · exact hBasis
    · exact rep.frame
  have hPre := SweepMemory.child_prefix_order s.memory ptr S Q old frames (node::rest) offset rep
  have gZero : g.naturals 30=0 := by
    exact (low 30 (by change 30<32;decide) (by intro h;have hv:=congrArg Fin.val h;change (30:ℕ)=24 at hv;omega)).trans hz
  have gOne : g.naturals 31=1 := by
    exact (low 31 (by change 31<32;decide) (by intro h;have hv:=congrArg Fin.val h;change (31:ℕ)=24 at hv;omega)).trans h1
  have gTwo : g.naturals 29=2 := by
    exact (low 29 (by change 29<32;decide) (by intro h;have hv:=congrArg Fin.val h;change (29:ℕ)=24 at hv;omega)).trans h2
  have gStart : g.naturals 3=offset := (nat 3 (by decide)).trans hStart
  have gOrder : g.naturals 5=node.order := nat 5 (by decide)
  have gRank : g.naturals 6=rank.val := (nat 6 (by decide)).trans hRank
  have gMarker : g.naturals 11=ptr.markers := (nat 11 (by decide)).trans hMarker
  have gCells : g.naturals 13=ptr.cells := (nat 13 (by decide)).trans hCells
  have gFour : g.naturals 4=s.naturals 4 := nat 4 (by decide)
  have gEight : g.naturals 8=s.naturals 8 := nat 8 (by decide)
  have gNine : g.reals 9=s.reals 9 := reals 9 (by decide)
  have gFive : g.reals 5=s.reals 5 := reals 5 (by decide)
  have gHor : g.naturals 22=if horizontal then 1 else 0 := (nat 22 (by decide)).trans hh
  have sep := layout.disjoint .cells .markers (by decide)
  change ptr.cells+4*n ≤ ptr.markers ∨ ptr.markers+(n+1) ≤ ptr.cells at sep
  obtain ⟨T₂,hT₂,cost₂,fpc,fs,fp,fb,next,count,partition,counters⟩ :=
    rank_partition_return k A tape g horizontal n ptr.markers ptr.cells
      (frames.flatMap FrameData.children) rest node rank gPartition gpc gs gHor
      (gStart.trans hPre.symm) (by rw [gFour,hStop,gStart]) gOrder gRank gMarker gCells
      gZero gOne gTwo (by omega) (by rw [gNine];exact hone)
      (by rw [gFive];exact hcut)
  subst T₂
  let T₂ := rankReturnSteps node.order rank.val
  let f := runFrom (levelProgram k) A tape g T₂
  have outside := rank_return_memory_outside k A tape g horizontal n node.order offset ptr.cells ptr.markers
    rank hPos hEnd gpc gs gHor gStart gOrder gRank gCells gMarker gZero gOne gTwo
  have protectedAfter (i : SweepBuffer) (hic : i≠.cells) (him : i≠.markers)
      (a : ℕ) (ha : InSweepBuffer ptr n i a) : f.memory a=g.memory a := by
    exact outside a (layout.outside .cells i (Ne.symm hic) a ha)
      (by have hm:=layout.outside .markers i (Ne.symm him) a ha; change a<ptr.markers ∨ ptr.markers+(n+1) ≤ a at hm;omega)
  have matrixFrame (i : SweepBuffer) (hi : i=.schur ∨ i=.basis ∨ i=.frame) :
      memoryMatrix n (sweepBase ptr i) f.memory=memoryMatrix n (sweepBase ptr i) g.memory := by
    apply memoryMatrix_interval_frame
    intro a hlo hhi
    apply protectedAfter i (by rcases hi with rfl|rfl|rfl <;>decide)
      (by rcases hi with rfl|rfl|rfl <;>decide) a
    exact ⟨hlo,by rcases hi with rfl|rfl|rfl <;>exact hhi⟩
  have copiedMatrix (i : SweepBuffer) (hi : i=.schur ∨ i=.basis) :
      memoryMatrix n (sweepBase ptr i) g.memory=memoryMatrix n (sweepBase ptr i) s.memory := by
    apply memoryMatrix_interval_frame
    intro a hlo hhi
    apply copyProtected i (by rcases hi with rfl|rfl <;>decide) a
    exact ⟨hlo,by rcases hi with rfl|rfl <;>exact hhi⟩
  have finalRep : SweepMemory f.memory ptr S Q old (frames++[frame]) rest (offset+node.order) := by
    apply SweepMemory.append s.memory f.memory ptr S Q old frames node rest offset frame rep rfl rfl
    · exact ⟨(positiveNodes_iff_map _).mpr (splitChildren_positive node horizontal rank hPos),
        splitChildren_sum node horizontal rank⟩
    · exact partition
    · intro i hi
      have ha : InSweepBuffer ptr n .snapshot (ptr.snapshot+i) := by
        change ptr.snapshot ≤ ptr.snapshot+i ∧ ptr.snapshot+i<ptr.snapshot+(n+1)
        omega
      exact (protectedAfter .snapshot (by decide) (by decide) _ ha).trans
        (copyProtected .snapshot (by decide) _ ha)
    · exact (matrixFrame .schur (Or.inl rfl)).trans ((copiedMatrix .schur (Or.inl rfl)).trans rep.schur)
    · exact (matrixFrame .basis (Or.inr (Or.inl rfl))).trans ((copiedMatrix .basis (Or.inr rfl)).trans rep.basis)
    · exact (matrixFrame .frame (Or.inr (Or.inr rfl))).trans gFrame
  have execution : runFrom (levelProgram k) A tape s (T₁+T₂)=f := Operational.runFrom_add A tape s T₁ T₂
  refine ⟨T₁+T₂,rfl,by dsimp [T₁];omega,?_⟩
  rw [execution]
  refine ⟨fpc,fs,fp.trans gp,fb.trans gb,?_,?_,finalRep,?_⟩
  · exact next.trans (congrArg (fun x => x+node.order) gStart)
  · rw [gEight] at count
    exact count
  · exact CounterFrame_trans k s g f gc counters

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
