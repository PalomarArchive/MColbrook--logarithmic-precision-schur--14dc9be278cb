module
public import Schur.MainSourceRepeatState
public import Schur.BFSSourceWork
public import Schur.BFSRepeatSourceHorizon
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_source_repeat_step {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (initial : State n) (D gridBits : ℕ) (hn : 1≤n)
    (numeric : SweepNumerics p n) (counter : CounterShape p gridBits initial)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (rounding : ∀j value,LevelPrefix tape p initial j value → j<D →
      ∀node∈value.nodes,node.order≠1 →
        let horizontal:=levelHorizontal j
        let lo:=if horizontal then node.cell.lowerY else node.cell.lowerX
        let hi:=if horizontal then node.cell.upperY else node.cell.upperX
        realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal) :
    ∀j value next s,j<D → SourceRepeatInvariant tape p initial D j value s →
      allScalar value.nodes=false → levelValue tape p (levelHorizontal j) value=some next →
      ∃T≤sourceRepeatLevelBudget p n,
        SourceRepeatInvariant tape p initial D (j+1) next (runFrom actualSubdivisionProgram A tape s T) := by
  intro j value next s before inv nonscalar success
  obtain ⟨T,hT,nextInv⟩:=source_repeat_invariant_step A tape p initial D j gridBits value next s inv
    numeric counter room before (rounding j value inv.path before) nonscalar success
  have cost:=source_level_work_bound p n hn value.nodes inv.state.partition.positive inv.state.partition.order_sum
  exact ⟨T,hT.trans cost,nextInv⟩

theorem main_source_repeat_prefix {inputOrder cap n : ℕ}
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
    (j : ℕ) (value : State n) (path : LevelPrefix tape p initial j value) (bound : j≤D) :
    ∃T≤j*sourceRepeatLevelBudget p n,
      SourceRepeatInvariant tape p initial D j value (runFrom actualSubdivisionProgram A tape s T) := by
  exact repeat_realizes_level_prefix_before actualLocalSplitKernel A tape p initial D (sourceRepeatLevelBudget p n)
    (SourceRepeatInvariant tape p initial D) (main_source_repeat_step A tape p initial D gridBits hn numeric counter room rounding)
    s ready j value path bound

theorem main_source_repeat_some {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (initial final : State n) (D gridBits : ℕ) (hn : 1≤n)
    (s : MachineState actualSubdivisionProgram) (ready : SourceRepeatInvariant tape p initial D 0 initial s)
    (numeric : SweepNumerics p n) (counter : CounterShape p gridBits initial)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (rounding : ∀j value,LevelPrefix tape p initial j value → j<D →
      ∀node∈value.nodes,node.order≠1 →
        let horizontal:=levelHorizontal j
        let lo:=if horizontal then node.cell.lowerY else node.cell.lowerX
        let hi:=if horizontal then node.cell.upperY else node.cell.upperX
        realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (success : iterateLevels tape p D 0 initial=some final) :
    ∃T≤D*sourceRepeatLevelBudget p n+1,
      let out:=runFrom actualSubdivisionProgram A tape s T
      out.pc=repeatLabel actualLocalSplitKernel 19 (by decide) ∧ out.status=.running ∧ out.naturals 23=0 ∧
        ∃last q,SourceRepeatInvariant tape p initial D last final q ∧
          out={q with pc:=repeatLabel actualLocalSplitKernel 19 (by decide)} := by
  exact repeat_iterate_some_before actualLocalSplitKernel A tape p D (sourceRepeatLevelBudget p n)
    (SourceRepeatInvariant tape p initial D) (source_repeat_invariant_control tape p initial D)
    (main_source_repeat_step A tape p initial D gridBits hn numeric counter room rounding)
    D 0 initial final s ready success (by omega)

end SchurFormal.MainVM
