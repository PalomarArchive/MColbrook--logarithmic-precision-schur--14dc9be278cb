module
public import Schur.MainSourceRepeatController
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem main_source_repeat_prefix_entry {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (initial : State n) (D gridBits : ℕ) (hn : 1≤n)
    (s : MachineState actualSubdivisionProgram) (ready : SourceRepeatInvariant tape p initial D 0 initial s)
    (numeric : SweepNumerics p n) (counter : CounterShape p gridBits initial)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (rounding : ∀j value,LevelPrefix tape p initial j value → j<D →
      ∀node∈value.nodes,node.order≠1 →
        let horizontal:=levelHorizontal j
        let lo:=if horizontal then node.cell.lowerY else node.cell.lowerX
        let hi:=if horizontal then node.cell.upperY else node.cell.upperX
        realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (j : ℕ) (value : State n) (path : LevelPrefix tape p initial j value)
    (before : j<D) (nonscalar : allScalar value.nodes=false) :
    ∃T≤j*sourceRepeatLevelBudget p n+4,
      let out:=runFrom actualSubdivisionProgram A tape s T
      out.pc=(repeatEmbedding actualLocalSplitKernel).labels 0 ∧ out.status=.running ∧
      SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 out)
        p (mainRepeatData n p.magnitude j) (levelHorizontal j) value ∧
      out.naturals 58=j ∧ out.naturals 59=D ∧ StorageInvariant out := by
  obtain ⟨T,hT,inv⟩:=main_source_repeat_prefix A tape p initial D gridBits hn s ready numeric counter room
    rounding j value path before.le
  let q : MachineState actualSubdivisionProgram:=runFrom actualSubdivisionProgram A tape s T
  have criterion:((q.naturals 8=q.naturals 0) ↔ allScalar value.nodes=true):=
    (source_repeat_invariant_control tape p initial D j value q inv).2.2.2
  have selected:q.naturals 8≠q.naturals 0:=by
    intro eq
    have h:=criterion.mp eq
    rw [nonscalar] at h
    cases h
  have entry:=repeat_level_control_entry actualLocalSplitKernel A tape q inv.pc inv.state.context.status
    selected (by rw [inv.level,inv.depth];exact before) inv.state.context.two
  have sourceEntry : runFrom actualSubdivisionProgram A tape q 4=levelEntryAfter actualLocalSplitKernel q:=entry
  refine ⟨T+4,by omega,?_⟩
  rw [runFrom_add,sourceEntry]
  exact ⟨rfl,inv.state.context.status,inv.state,inv.level,inv.depth,inv.storage⟩

end SchurFormal.MainVM
