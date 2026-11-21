module
public import Schur.MainAllPathsRepeatNext
public import Schur.BFSRepeatAllPathsCall
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_all_paths_repeat_step {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (n D gridBits M : ℕ) (numeric : SweepNumerics p n)
    (resources : ∀j,SweepNaturalResources p (mainRepeatData n p.magnitude j) M)
    (snapshot : ∀j,(mainRepeatData n p.magnitude j).snapshot+2*(n+1)≤M)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualSubdivisionProgram M)
    (s : MachineState actualSubdivisionProgram) (ready : MainAllPathsRepeatReady p n D gridBits M s)
    (nonscalar : s.naturals 8≠s.naturals 0) (below : s.naturals 58<D) :
    ∃T≤allPathsLevelBudget p n+5,
      let q:=runFrom actualSubdivisionProgram A tape s T
      RepeatLevelControl actualLocalSplitKernel s q ∧
        (q.naturals 23=0 → MainAllPathsRepeatReady p n D gridBits M (continueAfter actualLocalSplitKernel q)) ∧
        (∀r,q.naturals r≤M) ∧
        (∀t,t≤T → ∀r,(runFrom actualSubdivisionProgram A tape s t).naturals r≤M^(2^128)) ∧
        I0Memory n p.b q.memory := by
  obtain ⟨j,nodes,h⟩:=ready
  let d:=mainRepeatData n p.magnitude j
  let v : MachineState actualSubdivisionProgram:=levelEntryAfter actualLocalSplitKernel s
  have res:=resources j
  have before:j<D:=by rw [h.level] at below;exact below
  have entry:=repeat_level_control_entry actualLocalSplitKernel A tape s h.pc h.context.status nonscalar
    (by rw [h.depth];exact below) h.context.two
  have runEntry:runFrom actualSubdivisionProgram A tape s 4=v:=entry
  have vNative:=level_entry_natural_reset actualLocalSplitKernel s M res.suffix.two h.naturals
  have entryPrefix:=repeat_short_natural_prefix actualLocalSplitKernel A tape s M res.suffix.two literal h.naturals 4 (by decide)
  have frameRoom:d.frame+2*d.n*d.n≤M:=by
    have hb:d.frame+2*d.n*d.n+1≤M:=res.suffix.buffers .frame
    omega
  have markers:∀i,i≤d.n → SuffixOutside d.toSuffixData (d.markers+i):=by
    intro i hi
    exact main_sweep_marker_suffix_outside n p.magnitude _ _ i hi
  obtain ⟨T,hT,pc,hs,ret,native,through⟩:=repeat_all_paths_level_call A tape v p d (levelHorizontal j)
    nodes gridBits M rfl h.context h.partition h.count h.entries h.bits h.storage vNative
    (main_sweep_static_layout n p.magnitude _ _) (main_sweep_initialization_layout n p.magnitude _ _)
    (main_sweep_suffix_layout n p.magnitude _ _) markers numeric res frameRoom (snapshot j) room literal
  let q : MachineState actualSubdivisionProgram:=runFrom actualSubdivisionProgram A tape v T
  have qlevel:q.naturals 58=s.naturals 58:=ret.counters.1
  have qStore:StorageInvariant q:=runFrom_storageInvariant actualSubdivisionProgram A tape v h.storage T
  have safe:I0Memory n p.b q.memory:=main_all_paths_repeat_safe p n D gridBits M j nodes s q h ret
  have next:q.naturals 23=0 → MainAllPathsRepeatReady p n D gridBits M (continueAfter actualLocalSplitKernel q):=by
    intro normal
    exact main_all_paths_repeat_next p n D gridBits M j nodes s q h ret native qStore before normal
  have allPrefix:=prefix_naturals_append A tape s v 4 T (M^(2^128)) runEntry entryPrefix through
  refine ⟨4+T,?_,?_,?_,?_,allPrefix,?_⟩
  · have bound:T≤allPathsLevelBudget p n+1:=hT
    omega
  · rw [runFrom_add,runEntry]
    exact ⟨pc,hs,qlevel,ret.zero,ret.one,ret.flag⟩
  · rw [runFrom_add,runEntry]
    exact next
  · rw [runFrom_add,runEntry]
    exact native
  · rw [runFrom_add,runEntry]
    exact safe

end SchurFormal.MainVM
