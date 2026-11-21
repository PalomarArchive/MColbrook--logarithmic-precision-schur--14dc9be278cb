module
public import Schur.BFSSourceSweep
public import Schur.BFSSuffixSweepContext
public import Schur.BFSLevelSuffixKernel
public import Schur.CheckedNewtonSource
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM CheckedNewtonVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

structure SourceLevelState (s : MachineState actualLevelProgram) (p : Controls)
    (d : SweepData) (horizontal : Bool) (value : State d.n) : Prop where
  context : SweepContext actualLocalSplitKernel s p d horizontal
  partition : PhysicalPartition s.memory d.n d.markers d.cells value.nodes
  schur : memoryMatrix d.n d.schur s.memory=value.S
  basis : memoryMatrix d.n d.basis s.memory=value.Q
  bits : s.usedBits=value.usedBits
  entries : s.naturals 7=value.usedEntries
  count : s.naturals 8=value.nodes.length
  storage : StorageInvariant s

/-- The complete old-parent sweep and actual left-associated global suffix
refine one successful source level. -/
theorem source_level_body_some {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value next : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (suffixLayout : SuffixLayout d.toSuffixData)
    (partitionOutside : ∀addr,(d.cells ≤ addr ∧ addr<d.cells+4*d.n) ∨
      (d.markers ≤ addr ∧ addr ≤ d.markers+d.n) → SuffixOutside d.toSuffixData addr)
    (numeric : SweepNumerics p d.n)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ value.nodes,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hI : SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s s p d horizontal
      value.S value.Q value.nodes gridBits [] value.nodes 0 value.usedBits value.usedEntries)
    (hSome : levelValue tape p horizontal value=some next) :
    ∃T,T ≤ (value.nodes.map (fun node => parentSweepWork p node.order)).sum+512*(d.n+1)^3+1 ∧
      let f := runFrom actualLevelProgram A tape s T
      f.pc=controlLabel actualLocalSplitKernel 1199 (by decide) ∧
      SourceLevelState f p d.swapOutputs horizontal next ∧
      CounterFrame actualLocalSplitKernel s f := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at hSome
  obtain ⟨work,hWork,Y,hY,Qnext,hQ,left,hL,raw,hRaw,hOutput⟩ := hSome
  obtain ⟨safeY,Yeq⟩ := guardedMatrix_some_info p.magnitude _ Y hY
  subst Y
  obtain ⟨safeQ,Qeq⟩ := guardedMatrix_some_info p.magnitude _ Qnext hQ
  subst Qnext
  obtain ⟨safeL,Leq⟩ := guardedMatrix_some_info p.magnitude _ left hL
  subst left
  obtain ⟨safeRaw,RawEq⟩ := guardedMatrix_some_info p.magnitude _ raw hRaw
  subst raw
  subst next
  obtain ⟨T₁,hT₁,inv⟩ := source_sweep_refines A tape s s p d horizontal value.S value.Q
    value.nodes gridBits [] value.nodes 0 value.usedBits value.usedEntries work
    layout numeric hRoom hRound hI hWork
  let u := runFrom actualLevelProgram A tape s T₁
  have upc : u.pc=controlLabel actualLocalSplitKernel 12 (by decide) := inv.pc
  have uStart : u.naturals 3=d.n := by
    have hs:=inv.start
    simpa only [hI.memory.old_sum,Nat.zero_add] using hs
  have notLess : ¬u.naturals 3<u.naturals 0 := by rw [uStart,inv.context.order];omega
  let e := loopTestAfter actualLocalSplitKernel u
  have eRun := loop_test_steps actualLocalSplitKernel A tape u upc inv.context.status
  change runFrom actualLevelProgram A tape u 1=e at eRun
  have epc : e.pc=controlLabel actualLocalSplitKernel 1100 (by decide) := by
    simp only [e,loopTestAfter,if_neg notLess]
  have eControl : SweepControlFrame actualLocalSplitKernel u e :=
    ⟨inv.context.status,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have eContext := SweepContext.control_frame actualLocalSplitKernel u e p d horizontal
    inv.context eControl
  have eStore : StorageInvariant e := inv.storage
  have eRep : SweepMemory e.memory d.buffers value.S value.Q value.nodes work.1 [] d.n := by
    change SweepMemory u.memory d.buffers value.S value.Q value.nodes work.1 [] d.n
    have hr:=inv.memory
    change SweepMemory u.memory d.buffers value.S value.Q value.nodes
      ([]++work.1) [] (0+(value.nodes.map BlockNode.order).sum) at hr
    simpa only [List.nil_append,hI.memory.old_sum,Nat.zero_add] using hr
  let view : SuffixBuffer → Matrix (Fin d.n) (Fin d.n) ℂ :=
    fun i => memoryMatrix d.n (suffixBase d.toSuffixData i) e.memory
  have model : SuffixMatrixModel d.toSuffixData e.memory view := fun _=>rfl
  have frameView : view .frame=assembleFrames d.n work.1 := eRep.frame
  have basisView : view .basis=value.Q := eRep.basis
  have schurView : view .schur=value.S := eRep.schur
  have partition : PhysicalPartition e.memory d.n d.markers d.cells (work.1.flatMap FrameData.children) := by
    change PhysicalPartition e.memory d.n d.buffers.markers d.buffers.cells _
    simpa only [List.append_nil] using eRep.partition
  have markers : ∀j,j<d.n →
      (realValue (e.memory (d.markers+j))=0 ↔ boundaryMarker (work.1.flatMap FrameData.children) j=false) := by
    intro j hj
    have hm:=partition.markers j hj.le
    rw [partitionMarker_before_end _ _ _ hj] at hm
    exact hm
  obtain ⟨T₂,hT₂,ret⟩ := suffix_entry_value actualLocalSplitKernel A tape e p.b d.toSuffixData
    eContext.toSuffixContext suffixLayout numeric.precision eStore epc view model
    (work.1.flatMap FrameData.children) partition.order_sum markers
    (by rw [frameView,eContext.magnitude];exact safeY)
    (by rw [basisView,frameView,eContext.magnitude];exact safeQ)
    (by rw [frameView,schurView,eContext.magnitude];exact safeL)
    (by rw [frameView,schurView,eContext.magnitude];exact safeRaw)
  let f := runFrom actualLevelProgram A tape e T₂
  have fContext := suffix_value_sweep_context actualLocalSplitKernel e f p d horizontal
    _ _ eContext ret
  have fPartition : PhysicalPartition f.memory d.n d.markers d.cells (work.1.flatMap FrameData.children) :=
    physicalPartition_memory_frame e.memory f.memory d.n d.markers d.cells _ partition
      (fun addr ha=>ret.memory addr (partitionOutside addr ha))
  have execution : runFrom actualLevelProgram A tape s (T₁+1+T₂)=f := by
    rw [Operational.runFrom_add,Operational.runFrom_add,eRun]
  refine ⟨T₁+1+T₂,by omega,?_⟩
  rw [execution]
  refine ⟨ret.pc,?_,?_⟩
  · refine ⟨fContext,fPartition,?_,?_,?_,?_,?_,ret.storage⟩
    · have h:=ret.schurValue
      rw [frameView,schurView] at h
      exact h
    · have h:=ret.basisValue
      rw [basisView,frameView] at h
      exact h
    · exact ret.bits.trans inv.bit_position
    · exact (ret.naturals 7 (by norm_num [SuffixStableNative])).trans inv.entries
    · have h:=(ret.naturals 8 (by norm_num [SuffixStableNative])).trans inv.count
      change f.naturals 8=(([]++work.1).flatMap FrameData.children++[]).length at h
      simpa only [List.nil_append,List.append_nil] using h
  · exact CounterFrame_trans actualLocalSplitKernel s e f inv.controls.counters ret.counters

end SchurFormal.BFSLevelVM
