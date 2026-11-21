module
public import Schur.BFSLoadedNumericalRefinement
public import Schur.BFSReturnedFrameRefinement
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩
theorem loaded_parent_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (C : Matrix (Fin node.order) (Fin node.order) ℂ) (out : LocalSplitResult node.order)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hStart : s.naturals 3=offset) (hStop : s.naturals 4=offset+node.order)
    (hOrder : s.naturals 5=node.order)
    (hC : factorMemoryMatrix node.order s.memory (s.naturals 14)=C)
    (hused : s.naturals 7 ≤ p.entryCap)
    (hcap : ∀ r, r ≤ node.order → s.naturals 7+node.order*r ≤ p.entryCap →
      s.usedBits+2*p.wordWidth*(node.order*r) ≤ cap)
    (hRound :
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hvalue : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
      p.magnitude horizontal (node.cell.midpoint horizontal) C s.usedBits (s.naturals 7)=some out) :
    ∃ T, T ≤ numericalParentWork p node.order+28*node.order*node.order+9*node.order+198 ∧
      let f := runFrom actualLevelProgram A tape s T
      let frame : FrameData := ⟨offset,node,out.basis,splitChildren node horizontal out.rank⟩
      f.pc=controlLabel actualLocalSplitKernel 12 (by decide) ∧ f.status=.running ∧
      f.usedBits=out.nextBit ∧ f.naturals 3=offset+node.order ∧ f.naturals 7=out.nextEntry ∧
      f.naturals 8=s.naturals 8+(splitChildren node horizontal out.rank).length-1 ∧
      SweepContext actualLocalSplitKernel f p d horizontal ∧
      SweepMemory f.memory d.buffers S Q old (frames++[frame]) rest (offset+node.order) ∧
      StorageInvariant f ∧ SweepControlFrame actualLocalSplitKernel s f := by
  obtain ⟨T₁,hT₁,tpc,ts,tctx,trep,tstart,tstop,torder,tused,tcount,tbits,trank,tid,tflag,tentry,
      tbasis,tcut,tstore,tframe⟩ :=
    loaded_numerical_refines A tape s p d horizontal S Q old frames node rest offset C out
      ctx rep layout numeric storage hpc hStart hOrder hC hused hcap hRound hvalue
  let t := runFrom actualLevelProgram A tape s T₁
  obtain ⟨T₂,hT₂,fpc,fs,fbits,fstart,fused,fcount,fctx,frep,fstore,fframe⟩ :=
    returned_frame_refines A tape t p d horizontal S Q old frames node rest offset out
      tctx trep layout tstore tpc tstart (tstop.trans hStop) torder trank tid tflag tentry tbasis tcut
  let f := runFrom actualLevelProgram A tape t T₂
  have execution : runFrom actualLevelProgram A tape s (T₁+T₂)=f := Operational.runFrom_add A tape s T₁ T₂
  refine ⟨T₁+T₂,?_,?_⟩
  · calc
      T₁+T₂ ≤ (numericalParentWork p node.order+39)+(28*node.order*node.order+9*node.order+159) :=
        Nat.add_le_add hT₁ hT₂
      _ = numericalParentWork p node.order+28*node.order*node.order+9*node.order+198 := by omega
  · rw [execution]
    refine ⟨fpc,fs,fbits.trans tbits,fstart,fused,?_,fctx,frep,fstore,?_⟩
    · change f.naturals 8=t.naturals 8+(splitChildren node horizontal out.rank).length-1 at fcount
      change t.naturals 8=s.naturals 8 at tcount
      rw [tcount] at fcount
      exact fcount
    · exact SweepControlFrame.trans actualLocalSplitKernel s t f tframe fframe
end SchurFormal.BFSLevelVM
