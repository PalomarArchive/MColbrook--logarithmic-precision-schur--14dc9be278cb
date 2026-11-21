module
public import Schur.BFSPreparedNumericalBounds
public import Schur.BFSSweepArbitraryMemoryFrame
public import Schur.BFSSweepNaturalResources
public import Schur.BFSSweepControlFrame
public import Schur.BFSSweepNumerics
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical LocalSplitVM NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters:=⟨by change (224:ℕ)≠0;decide⟩

structure LoadedNumericalReturn (s t : MachineState actualLevelProgram)
    (p : Controls) (d : SweepData) (horizontal : Bool) : Prop where
  pc : t.pc=controlLabel actualLocalSplitKernel 74 (by decide)
  context : SweepContext actualLocalSplitKernel t p d horizontal
  start : t.naturals 3=s.naturals 3
  stop : t.naturals 4=s.naturals 4
  order : t.naturals 5=s.naturals 5
  used : t.naturals 7=s.naturals 7
  count : t.naturals 8=s.naturals 8
  flag : t.naturals 198=0 ∨t.naturals 198=1
  identity : t.naturals 197=0 ∨t.naturals 197=1
  rank : t.naturals 198=0→t.naturals 196≤s.naturals 5
  entries : s.naturals 7≤t.naturals 199 ∧t.naturals 199≤p.entryCap
  storage : StorageInvariant t
  live : ∀i a,InSweepBuffer d.buffers d.n i a→t.memory a=s.memory a
  protectedPrefix : ∀a,a<d.localBasis→a<d.workspace→a≠d.scratch→t.memory a=s.memory a
  normalEntries : t.naturals 198=0→t.naturals 199=
    if t.naturals 196=0 ∨t.naturals 196=s.naturals 5 then s.naturals 7
    else s.naturals 7+s.naturals 5*t.naturals 196
  normalBits : t.naturals 198=0→t.usedBits=s.usedBits+2*p.wordWidth*(t.naturals 199-s.naturals 7)
  control : SweepControlFrame actualLocalSplitKernel s t

theorem loaded_numerical_all_paths_bounded {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hm : 0<s.naturals 5) (hbound : s.naturals 3+s.naturals 5≤d.n)
    (hused : s.naturals 7≤p.entryCap)
    (hcap : ∀r,r≤s.naturals 5→s.naturals 7+s.naturals 5*r≤p.entryCap→
      s.usedBits+2*p.wordWidth*(s.naturals 5*r)≤cap)
    (M : ℕ) (res : SweepNaturalResources p d M) (hNat : ∀r,s.naturals r≤M)
    (literal : NativeLiteralBound actualLevelProgram M) :
    ∃steps,steps≤(p.newtonCount+2)*32768*(s.naturals 5+1)^3+
      1024*(s.naturals 5+1)^2*(p.wordWidth+p.seriesCount+1)+39 ∧
      LoadedNumericalReturn s (runFrom actualLevelProgram A tape s steps) p d horizontal ∧
      (∀r,(runFrom actualLevelProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom actualLevelProgram A tape s u).naturals r≤M^(2^64)) := by
  have hmn:s.naturals 5≤d.n:=by omega
  have domain:=SweepNumerics.block p d.n (s.naturals 5) numeric hmn
  have resources:SplitNaturalResources
      (preparedSplitData s p.magnitude horizontal (preparedActualCut s p.b horizontal)) M:=by
    simpa only [preparedSplitData,ctx.compact,ctx.localBasis,ctx.workspace,ctx.count,ctx.width,
      ctx.terms,ctx.ell,ctx.entryCap] using
      SweepNaturalResources.split p d M (s.naturals 5) res hmn horizontal (preparedActualCut s p.b horizontal)
  have square:=Nat.mul_le_mul hmn hmn
  obtain ⟨T,hT,pc,status,precision,bits,flag,identity,rank,entries,store,cut,naturals,reals,
      counters,outside,reset,through,normalEntries,normalBits⟩:=
    prepared_numerical_all_paths_bounded A tape s p.b p.magnitude horizontal numeric.precision (by omega)
      domain.1 domain.2 (by simpa only [ctx.ell] using numeric.endpoint)
      (by simpa only [ctx.ell,ctx.width] using numeric.uniform)
      (by simpa only [ctx.width] using numeric.word)
      (by simpa only [ctx.terms] using numeric.series)
      (by simpa only [ctx.terms] using numeric.scaled)
      hpc ctx.status ctx.precision storage ctx.horizontal ctx.realTwo ctx.zero ctx.one ctx.two
      (by simpa only [ctx.magnitude] using ctx.upper)
      (by simpa only [ctx.terms] using ctx.logTwo)
      (by simpa only [ctx.terms] using ctx.pi)
      (by rw [ctx.compact,ctx.workspace];have sep:=layout.compact_work;nlinarith)
      (by rw [ctx.localBasis,ctx.workspace];have sep:=layout.basis_work;nlinarith)
      (by simpa only [ctx.entryCap] using hused)
      (by simpa only [ctx.entryCap,ctx.width] using hcap)
      M resources hNat (by rw [ctx.cells];exact SweepNaturalResources.cells_at_parent p d M (s.naturals 3) res (by omega)) literal
  let t:=runFrom actualLevelProgram A tape s T
  have control:SweepControlFrame actualLocalSplitKernel s t:=
    sweep_control_frame_of_bounds actualLocalSplitKernel s t status (precision.trans ctx.precision.symm)
      (fun r hr h64 _ _ _ _=>naturals r hr h64) reals
  have context:=SweepContext.control_frame actualLocalSplitKernel s t p d horizontal ctx control
  have low (r : Fin (actualLevelProgram.extraNaturals+3)) (hr:r.val<32) :t.naturals r=s.naturals r:=
    naturals r (Or.inl hr) (by omega)
  have memory : ∀a,(a<d.localBasis ∨d.localBasis+2*s.naturals 5*s.naturals 5≤a) →
      (a<d.workspace ∨LocalSplitWorkspace.envelope d.workspace (s.naturals 5)≤a) →a≠d.scratch→t.memory a=s.memory a:=by
    simpa only [ctx.localBasis,ctx.workspace,ctx.scratch] using outside
  have live:=SweepKernelLayout.kernel_protected s.memory t.memory d.buffers d.compact
    d.localBasis d.workspace d.scratch layout.kernel hmn memory
  refine ⟨T,?_,?_,reset,through⟩
  · simpa only [ctx.count,ctx.width,ctx.terms] using hT
  · refine ⟨pc,context,low 3 (by change 3<32;decide),low 4 (by change 4<32;decide),
      low 5 (by change 5<32;decide),low 7 (by change 7<32;decide),low 8 (by change 8<32;decide),
      flag,identity,rank,?_,store,live,?_,normalEntries,?_,control⟩
    · simpa only [ctx.entryCap] using entries
    · intro a ha hw hn;exact memory a (Or.inl ha) (Or.inl hw) hn
    · simpa only [ctx.width] using normalBits

#print axioms loaded_numerical_all_paths_bounded
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
