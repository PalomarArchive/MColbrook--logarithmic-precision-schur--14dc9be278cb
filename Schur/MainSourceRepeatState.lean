module
public import Schur.MainSweepSuffixLayout
public import Schur.BFSSourceRepeatCycle
public import Schur.SubdivisionPacketFit
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

@[expose] def mainRepeatData (n : ℕ) (R : ℝ) (j : ℕ) : SweepData :=
  mainSweepData n R (levelHorizontal j) (levelHorizontal j)

theorem levelHorizontal_successor (j : ℕ) : levelHorizontal (j+1)=!(levelHorizontal j) := by
  have lt:=Nat.mod_lt j (show 0<2 by decide)
  by_cases odd:j%2=1
  · simp [levelHorizontal,Nat.add_mod,odd]
  · have even:j%2=0:=by omega
    simp [levelHorizontal,Nat.add_mod,even]

theorem main_repeat_data_swap (n : ℕ) (R : ℝ) (j : ℕ) :
    (mainRepeatData n R j).swapOutputs=mainRepeatData n R (j+1) := by
  rw [mainRepeatData,mainRepeatData,levelHorizontal_successor]
  cases levelHorizontal j <;> rfl

structure SourceRepeatInvariant {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (initial : State n) (D j : ℕ) (value : State n)
    (s : MachineState actualSubdivisionProgram) : Prop where
  pc : s.pc=repeatLabel actualLocalSplitKernel 4 (by decide)
  state : SourceLevelState (repeatPreparedProjection s) p
    (mainRepeatData n p.magnitude j) (levelHorizontal j) value
  level : s.naturals 58=j
  depth : s.naturals 59=D
  path : LevelPrefix tape p initial j value
  storage : StorageInvariant s

theorem source_repeat_invariant_control {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (initial : State n) (D j : ℕ) (value : State n)
    (s : MachineState actualSubdivisionProgram) (inv : SourceRepeatInvariant tape p initial D j value s) :
    s.pc=repeatLabel actualLocalSplitKernel 4 (by decide) ∧ s.status=.running ∧
      s.naturals 23=0 ∧ ((s.naturals 8=s.naturals 0) ↔ allScalar value.nodes=true) := by
  have count:s.naturals 8=value.nodes.length:=inv.state.count
  have order:s.naturals 0=n:=inv.state.context.order
  refine ⟨inv.pc,inv.state.context.status,inv.state.context.flag,?_⟩
  rw [count,order]
  exact (positive_partition_allScalar_iff value.nodes n inv.state.partition.positive
    inv.state.partition.order_sum).symm

theorem source_repeat_invariant_step {inputOrder cap n : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (initial : State n) (D j gridBits : ℕ) (value next : State n)
    (s : MachineState actualSubdivisionProgram) (inv : SourceRepeatInvariant tape p initial D j value s)
    (numeric : SweepNumerics p n) (counter : CounterShape p gridBits initial)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap) (before : j<D)
    (rounding : ∀node∈value.nodes,node.order≠1 →
      let horizontal:=levelHorizontal j
      let lo:=if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi:=if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (nonscalar : allScalar value.nodes=false)
    (success : levelValue tape p (levelHorizontal j) value=some next) :
    ∃T≤sourceLevelWork p n value.nodes+7,
      SourceRepeatInvariant tape p initial D (j+1) next (runFrom actualSubdivisionProgram A tape s T) := by
  let d:=mainRepeatData n p.magnitude j
  have counts:=LevelPrefix_counters inv.path gridBits counter
  have outside : ∀addr,(d.cells≤addr ∧ addr<d.cells+4*d.n) ∨
      (d.markers≤addr ∧ addr≤d.markers+d.n) → SuffixOutside d.toSuffixData addr := by
    intro addr ha
    rcases ha with cell | marker
    · exact main_sweep_cells_suffix_outside n p.magnitude _ _ addr cell.1 cell.2
    · have markerEnd:addr≤d.markers+n:=marker.2
      have offset:addr-d.markers≤n:=by omega
      have h : SuffixOutside d.toSuffixData (d.markers+(addr-d.markers)):=
        main_sweep_marker_suffix_outside n p.magnitude (levelHorizontal j) (levelHorizontal j)
        (addr-d.markers) offset
      have address:d.markers+(addr-d.markers)=addr:=by omega
      rw [address] at h
      exact h
  obtain ⟨T,hT,pc,rep,level,depth,store⟩:=repeat_level_cycle_some A tape s p d value next j gridBits
    (main_sweep_static_layout n p.magnitude _ _) (main_sweep_initialization_layout n p.magnitude _ _)
    (main_sweep_suffix_layout n p.magnitude _ _) outside numeric inv.pc inv.state inv.storage
    inv.level (by rw [inv.depth];exact before) counts.2 counts.1 room rounding nonscalar success
  have transported : SourceLevelState (repeatPreparedProjection (runFrom actualSubdivisionProgram A tape s T))
      p (mainRepeatData n p.magnitude (j+1)) (levelHorizontal (j+1)) next := by
    dsimp only [d,mainRepeatData] at rep ⊢
    cases h:levelHorizontal j
    · rw [levelHorizontal_successor,h] at rep ⊢
      exact rep
    · rw [levelHorizontal_successor,h] at rep ⊢
      exact rep
  exact ⟨T,hT,pc,transported,level,depth.trans inv.depth,LevelPrefix.step inv.path nonscalar success,store⟩

end SchurFormal.MainVM
