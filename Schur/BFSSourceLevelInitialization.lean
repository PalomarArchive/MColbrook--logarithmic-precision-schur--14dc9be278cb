module
public import Schur.BFSSourceLevelBody
public import Schur.BFSLevelInitializationMemory
public import Schur.BFSLevelInitializationFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem source_level_initialization {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 0 (by decide))
    (rep : SourceLevelState s p d horizontal value)
    (hused : value.usedEntries ≤ p.entryCap)
    (hLedger : value.usedBits=2*p.wordWidth*value.usedEntries+gridBits) :
    let f := runFrom actualLevelProgram A tape s (8*d.n*d.n+24*d.n+63)
    SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) f f p d horizontal
      value.S value.Q value.nodes gridBits [] value.nodes 0 value.usedBits value.usedEntries ∧
      CounterFrame actualLocalSplitKernel s f := by
  let f := runFrom actualLevelProgram A tape s (8*d.n*d.n+24*d.n+63)
  obtain ⟨fctx,fstart,fused,fcount,flevel,fdepth,fstore⟩ :=
    level_initialized_context actualLocalSplitKernel A tape s p d horizontal hpc rep.context rep.storage
  have hReturn := level_initialized_return actualLocalSplitKernel A tape s d.n hpc rep.context.status rep.context.order
  have bits : f.usedBits=value.usedBits := hReturn.2.2.2.1.trans rep.bits
  have memory := level_initialized_memory A tape s d hpc rep.context.status rep.context.order
    rep.context.frame rep.context.markers rep.context.snapshot initLayout
  let m₀ := Function.update s.memory (s.naturals 26) (s.reals 8)
  have before (i : SweepBuffer) (a : ℕ) (ha : InSweepBuffer d.buffers d.n i a) : m₀ a=s.memory a := by
    have hdiff := layout.kernel.scratch i a ha
    rw [← rep.context.scratch] at hdiff
    exact Function.update_of_ne hdiff _ _
  have partition : PhysicalPartition m₀ d.n d.markers d.cells value.nodes := by
    apply physicalPartition_memory_frame s.memory m₀ d.n d.markers d.cells value.nodes rep.partition
    intro a ha
    rcases ha with ha|ha
    · exact before .cells a ha
    · exact before .markers a (by change d.markers ≤ a ∧ a<d.markers+(d.n+1);omega)
  have schur : memoryMatrix d.n d.schur m₀=value.S :=
    (memoryMatrix_interval_frame s.memory m₀ d.schur
      (fun a hlo hhi=>before .schur a ⟨hlo,hhi⟩)).trans rep.schur
  have basis : memoryMatrix d.n d.basis m₀=value.Q :=
    (memoryMatrix_interval_frame s.memory m₀ d.basis
      (fun a hlo hhi=>before .basis a ⟨hlo,hhi⟩)).trans rep.basis
  have frameMemory := initialized_sweep_memory d m₀ (s.reals 8) value.S value.Q value.nodes
    initLayout rep.context.realZero partition schur basis
  have fmemory : SweepMemory f.memory d.buffers value.S value.Q value.nodes [] value.nodes 0 := by
    rw [memory]
    exact frameMemory
  have controls : SweepControlFrame actualLocalSplitKernel f f :=
    ⟨fctx.status,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  refine ⟨⟨fctx,fmemory,fstore,hReturn.1,fstart,fused.trans rep.entries,bits,?_,hused,hLedger,controls⟩,
    flevel,fdepth⟩
  change f.naturals 8=value.nodes.length
  exact fcount.trans rep.count

end SchurFormal.BFSLevelVM
