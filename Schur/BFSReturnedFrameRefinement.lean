module
public import Schur.BFSActualPrograms
public import Schur.BFSLevelReadyBasisOrder
public import Schur.BFSLevelFrameRefinement
public import Schur.BFSLevelFrameControl
public import Schur.BFSSweepLayout
public import Schur.BFSSweepControlFrame
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

/-- Every successful numerical return appends the exact source frame, including
the identity branch, and re-establishes the complete physical loop invariant. -/
theorem returned_frame_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (out : LocalSplitResult node.order)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 74 (by decide))
    (hStart : s.naturals 3=offset) (hStop : s.naturals 4=offset+node.order)
    (hOrder : s.naturals 5=node.order)
    (hrank : s.naturals 196=out.rank.val)
    (hidentity : s.naturals 197=(if out.rank.val=0 ∨ out.rank.val=node.order then 1 else 0))
    (hflag : s.naturals 198=0) (hentry : s.naturals 199=out.nextEntry)
    (hbasis : if out.rank.val=0 ∨ out.rank.val=node.order then out.basis=1
      else memoryMatrix node.order d.localBasis s.memory=out.basis)
    (hcut : realValue (s.reals 5)=node.cell.midpoint horizontal) :
    ∃ T, T ≤ 28*node.order*node.order+9*node.order+159 ∧
      let f := runFrom actualLevelProgram A tape s T
      let frame : FrameData := ⟨offset,node,out.basis,splitChildren node horizontal out.rank⟩
      f.pc=controlLabel actualLocalSplitKernel 12 (by decide) ∧ f.status=.running ∧
      f.usedBits=s.usedBits ∧ f.naturals 3=offset+node.order ∧ f.naturals 7=out.nextEntry ∧
      f.naturals 8=s.naturals 8+(splitChildren node horizontal out.rank).length-1 ∧
      SweepContext actualLocalSplitKernel f p d horizontal ∧
      SweepMemory f.memory d.buffers S Q old (frames++[frame]) rest (offset+node.order) ∧
      StorageInvariant f ∧ SweepControlFrame actualLocalSplitKernel s f := by
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hmn : node.order ≤ d.n := by omega
  obtain ⟨T₁,hT₁,gpc,gs,gbasis,gp,gb,gr,gSix,gSeven,gn,gCounters,gOutside⟩ :=
    numerical_basis_ready_of_order actualLocalSplitKernel A tape s node.order hOrder out hpc ctx.status
      hrank hidentity hflag hentry (by simpa only [ctx.localBasis] using hbasis)
      ctx.zero ctx.one ctx.two ctx.realZero ctx.realOne
  let g := runFrom actualLevelProgram A tape s T₁
  change g.naturals 6=out.rank.val at gSix
  change g.naturals 7=out.nextEntry at gSeven
  have gControl : SweepControlFrame actualLocalSplitKernel s g := by
    refine ⟨gs,gp,?_,?_⟩
    · intro r hr
      have hlow : r.val<32 ∨ 41 ≤ r.val := by dsimp only [FixedSweepNatural] at hr;omega
      apply gn r hlow
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=6 at hv
        dsimp only [FixedSweepNatural] at hr;omega
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=7 at hv
        dsimp only [FixedSweepNatural] at hr;omega
    · intro r _
      exact congrFun gr r
  have gContext := SweepContext.control_frame actualLocalSplitKernel s g p d horizontal ctx gControl
  have gRep : SweepMemory g.memory d.buffers S Q old frames (node::rest) offset := by
    apply kernel_sweep_memory_frame s.memory g.memory d.buffers S Q old frames (node::rest)
      offset node.order d.compact d.localBasis d.workspace d.scratch rep layout.kernel hmn
    intro a ha _ _
    exact gOutside a (by simpa only [ctx.localBasis] using ha)
  have stable (j : ℕ) (hj : j<32) (h6 : j≠6) (h7 : j≠7) :
      g.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩ := by
    apply gn _ (Or.inl hj)
    · intro heq;have hv:=congrArg Fin.val heq;change j=6 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change j=7 at hv;omega
  have gStart : g.naturals 3=offset := (stable 3 (by decide) (by decide) (by decide)).trans hStart
  have gStop : g.naturals 4=offset+node.order := (stable 4 (by decide) (by decide) (by decide)).trans hStop
  have gOrder : g.naturals 5=node.order := (stable 5 (by decide) (by decide) (by decide)).trans hOrder
  have gCount : g.naturals 8=s.naturals 8 := stable 8 (by decide) (by decide) (by decide)
  have gBasis : memoryMatrix node.order (g.naturals 15) g.memory=out.basis := by
    have hb := gbasis
    rw [ctx.localBasis] at hb
    change memoryMatrix node.order d.localBasis g.memory=out.basis at hb
    rw [gContext.localBasis]
    exact hb
  have gCut : realValue (g.reals 5)=node.cell.midpoint horizontal :=
    (congrArg realValue (congrFun gr 5)).trans hcut
  obtain ⟨T₂,hTime₂,hT₂,fpc,fs,fp,fb,fStart,fCount,fRep,fCounters⟩ :=
    frame_parent_refines actualLocalSplitKernel A tape g horizontal d.buffers S Q old frames node rest offset
      out.rank out.basis gRep layout.sweep gpc gs gContext.order gStart gStop gOrder gSix
      gContext.frame gContext.markers gContext.cells gContext.horizontal gContext.zero gContext.one
      gContext.two gBasis (by simpa only [gContext.localBasis,SweepData.buffers] using layout.frame_separated d node.order offset hEnd)
      (by rw [gContext.realOne];norm_num) gCut
  let f := runFrom actualLevelProgram A tape g T₂
  have hRank : g.naturals 6 ≤ g.naturals 5 := by have hr:=out.rank.isLt;omega
  have registerFrames := frame_parent_register_frames actualLocalSplitKernel A tape g horizontal
    gpc gs gContext.horizontal hRank gContext.zero gContext.one gContext.two
  dsimp only at registerFrames
  rw [gOrder,gSix,← hTime₂] at registerFrames
  obtain ⟨fn,fr,fSeven⟩ := registerFrames
  have fControl : SweepControlFrame actualLocalSplitKernel g f := ⟨fs,fp,fn,fr⟩
  have fContext := SweepContext.control_frame actualLocalSplitKernel g f p d horizontal gContext fControl
  have execution : runFrom actualLevelProgram A tape s (T₁+T₂)=f :=
    Operational.runFrom_add A tape s T₁ T₂
  have stored := runFrom_storageInvariant actualLevelProgram A tape s storage (T₁+T₂)
  rw [execution] at stored
  refine ⟨T₁+T₂,?_,?_⟩
  · calc
      T₁+T₂ ≤ (8*node.order*node.order+5*node.order+22)+((20*node.order+4)*node.order+137) :=
        Nat.add_le_add hT₁ hT₂
      _ = 28*node.order*node.order+9*node.order+159 := by ring
  · rw [execution]
    refine ⟨fpc,fs,fb.trans gb,fStart,fSeven.trans gSeven,?_,fContext,fRep,stored,?_⟩
    · change f.naturals 8=g.naturals 8+(splitChildren node horizontal out.rank).length-1 at fCount
      rw [gCount] at fCount
      exact fCount
    · exact SweepControlFrame.trans actualLocalSplitKernel s g f gControl fControl

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
