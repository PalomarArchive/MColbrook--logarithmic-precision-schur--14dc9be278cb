module
public import Schur.MainInitialRun
public import Schur.MainRootRunLayout
public import Schur.BFSDyadicMidpoints
public import Schur.SubdivisionPacketFit
public import Schur.BitWordArithmetic
public section
namespace SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem LevelPrefix_cellDepth {cap n : ℕ} {tape : FairBitTape cap} {p : Controls}
    {initial value : State n} {j : ℕ} (path : LevelPrefix tape p initial j value)
    (root : CellSubdivision.Cell) (depth : CellDepth root 0 initial.nodes) :
    CellDepth root j value.nodes := by
  induction path with
  | initial => exact depth
  | step previous nonscalar execution ih =>
    exact levelValue_some_cellDepth _ _ _ _ _ _ ih execution

end SchurFormal.SubdivisionValue

namespace SchurFormal.MainVM
open Operational SubdivisionValue ExplicitSchedule ControlGrowth RandomWordVM CellSubdivision
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

@[expose] noncomputable def mainSourceInitialState {cap n : ℕ} (tape : FairBitTape cap)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) : State n :=
  SubdivisionValue.initialState M0 (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
    (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)

theorem main_source_initial_counter {cap n : ℕ} (tape : FairBitTape cap)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (hv : Valid n kd kp) :
    CounterShape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (2*(requestParameters n kd kp).mG) (mainSourceInitialState tape M0 kd kp) := by
  refine ⟨rfl,?_⟩
  change n*n≤n^3
  simpa only [pow_two] using Nat.pow_le_pow_right hv.1 (show 2≤3 by decide)

theorem main_source_prefix_rounded_midpoints {cap n : ℕ} (tape : FairBitTape cap)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (hv : Valid n kd kp)
    (j : ℕ) (value : State n)
    (path : LevelPrefix tape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (mainSourceInitialState tape M0 kd kp) j value)
    (before : j<(requestParameters n kd kp).D) :
    ∀node∈value.nodes,node.order≠1 →
      let horizontal:=levelHorizontal j
      let lo:=if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi:=if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits (requestedPrecision n kd kp)
        (realValue (roundBits (requestedPrecision n kd kp) (lo+hi))/2))=node.cell.midpoint horizontal := by
  let p:=requestParameters n kd kp
  let root:=rootCell (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
  have initialDepth:CellDepth root 0 (mainSourceInitialState tape M0 kd kp).nodes:=
    initialState_cellDepth M0 _ _ _ _
  have depth:=LevelPrefix_cellDepth path root initialDepth
  have initialPositive:PositiveNodes (mainSourceInitialState tape M0 kd kp).nodes:=by
    intro node member
    have eq:node=⟨n,root⟩:=by simpa only [mainSourceInitialState,SubdivisionValue.initialState,List.mem_singleton] using member
    rw [eq]
    exact hv.1
  have initialSum:((mainSourceInitialState tape M0 kd kp).nodes.map BlockNode.order).sum=n:=by rfl
  have partition:=LevelPrefix_partition path initialPositive initialSum
  let jx : Fin (2^p.mG):=⟨readWord tape (mainInitialBits n kd kp) p.mG,readWord_lt _ _ _⟩
  let jy : Fin (2^p.mG):=⟨readWord tape (mainInitialBits n kd kp+p.mG) p.mG,readWord_lt _ _ _⟩
  have exactGrid:=main_root_grid_domain n kd kp hv
  exact cellDepth_rounded_midpoints (requestedPrecision n kd kp) p.H p.mG j jx jy value.nodes
    (requestedPrecision_ge_two n kd kp) exactGrid.2 exactGrid.1 before partition.1 depth

end SchurFormal.MainVM
