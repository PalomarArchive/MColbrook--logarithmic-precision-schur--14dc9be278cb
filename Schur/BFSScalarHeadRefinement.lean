module
public import Schur.BFSActualPrograms
public import Schur.BFSLevelScalarRefinement
public import Schur.BFSSweepControlFrame
public import Schur.BFSSweepLayout
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem scalar_head_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (head : FrameData×ℕ×ℕ)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 12 (by decide))
    (hStart : s.naturals 3=offset) (hOrder : node.order=1)
    (hSome : processHead tape p horizontal S node offset s.usedBits (s.naturals 7)=some head) :
    ∃ T, T ≤ 25 ∧
      let f := runFrom actualLevelProgram A tape s T
      f.pc=controlLabel actualLocalSplitKernel 12 (by decide) ∧ f.status=.running ∧
      f.usedBits=head.2.1 ∧ f.naturals 3=offset+node.order ∧ f.naturals 7=head.2.2 ∧
      f.naturals 8=s.naturals 8+head.1.children.length-1 ∧
      SweepContext actualLocalSplitKernel f p d horizontal ∧
      SweepMemory f.memory d.buffers S Q old (frames++[head.1]) rest (offset+node.order) ∧
      StorageInvariant f ∧ SweepControlFrame actualLocalSplitKernel s f := by
  obtain ⟨_,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  let point := address d.frame d.n offset offset
  have hpoint : InSweepBuffer d.buffers d.n .frame point := by
    have hi : offset<d.n := by omega
    have hb := address_bounds (base:=d.frame) hi hi
    change d.frame ≤ point ∧ point<d.frame+2*d.n*d.n
    dsimp only [point]
    omega
  have safe : ScalarStoreSafe d.buffers d.n point := by
    refine ⟨layout.sweep.outside .schur .frame (by decide) point hpoint,
      layout.sweep.outside .basis .frame (by decide) point hpoint,
      layout.sweep.outside .cells .frame (by decide) point hpoint,?_,?_⟩
    · have hs := layout.sweep.outside .markers .frame (by decide) point hpoint
      change point<d.markers ∨ d.markers+(d.n+1) ≤ point at hs
      change point<d.markers ∨ d.markers+d.n<point
      omega
    · have hs := layout.sweep.outside .snapshot .frame (by decide) point hpoint
      change point<d.snapshot ∨ d.snapshot+(d.n+1) ≤ point at hs
      change point<d.snapshot ∨ d.snapshot+d.n<point
      omega
  obtain ⟨T,hT,hValue,fpc,fs,fp,fb,fStart,fRep,fn,fr,counters⟩ :=
    scalar_parent_refines actualLocalSplitKernel A tape s d.buffers S Q old frames node rest offset
      p horizontal rep hOrder hpc ctx.status ctx.order ctx.snapshot hStart ctx.frame ctx.zero ctx.one
      ctx.two ctx.realZero ctx.realOne safe
  have he : head=(⟨offset,node,1,[node]⟩,s.usedBits,s.naturals 7) :=
    Option.some.inj (hSome.symm.trans hValue)
  subst head
  let f := runFrom actualLevelProgram A tape s T
  have control : SweepControlFrame actualLocalSplitKernel s f := by
    refine ⟨fs,fp,?_,?_⟩
    · intro r hr
      apply fn r (by dsimp only [FixedSweepNatural] at hr;omega)
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=3 at hv
        dsimp only [FixedSweepNatural] at hr;omega
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=4 at hv
        dsimp only [FixedSweepNatural] at hr;omega
      · intro heq;have hv:=congrArg Fin.val heq;change r.val=5 at hv
        dsimp only [FixedSweepNatural] at hr;omega
    · intro r hr
      apply fr r
      intro heq;have hv:=congrArg Fin.val heq;change r.val=16 at hv
      dsimp only [FixedSweepReal] at hr;omega
  have fContext := SweepContext.control_frame actualLocalSplitKernel s f p d horizontal ctx control
  have fUsed : f.naturals 7=s.naturals 7 := fn 7 (Or.inl (by change 7<32;decide))
    (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=3 at hv;omega)
    (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=4 at hv;omega)
    (by intro heq;have hv:=congrArg Fin.val heq;change (7:ℕ)=5 at hv;omega)
  have fCount : f.naturals 8=s.naturals 8 := fn 8 (Or.inl (by change 8<32;decide))
    (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=3 at hv;omega)
    (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=4 at hv;omega)
    (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=5 at hv;omega)
  refine ⟨T,hT,fpc,fs,fb,?_,fUsed,?_,fContext,?_,?_,control⟩
  · change f.naturals 3=offset+node.order
    rw [hOrder]
    exact fStart
  · simpa using fCount
  · change SweepMemory f.memory d.buffers S Q old
      (frames++[⟨offset,node,1,[node]⟩]) rest (offset+node.order)
    have hoff : offset+node.order=offset+1 := congrArg (Nat.add offset) hOrder
    rw [hoff]
    exact fRep
  · exact runFrom_storageInvariant actualLevelProgram A tape s storage T

end SchurFormal.BFSLevelVM
