module
public import Schur.MainSourceRepeatCallLayout
public import Schur.BFSAllPathsLevelReturn
public import Schur.MainExceptionalMemory
public import Schur.BFSRepeatEntryBounds
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

structure MainAllPathsRepeatState (p : Controls) (n D gridBits M j : ℕ)
    (nodes : List BlockNode) (s : MachineState actualSubdivisionProgram) : Prop where
  pc : s.pc=repeatLabel actualLocalSplitKernel 4 (by decide)
  within : j≤D
  level : s.naturals 58=j
  depth : s.naturals 59=D
  context : SweepContext actualLocalSplitKernel (repeatPreparedProjection s) p
    (mainRepeatData n p.magnitude j) (levelHorizontal j)
  partition : MarkerPartition s.memory n (BFSHeap.base n .markers) nodes
  count : s.naturals 8=nodes.length
  entries : s.naturals 7≤p.entryCap
  bits : s.usedBits=2*p.wordWidth*(s.naturals 7)+gridBits
  storage : StorageInvariant s
  terminal : allScalar nodes=true → UpperTriangular (MultiplyVM.memoryMatrix n (s.naturals 9) s.memory)
  exceptional : I0Memory n p.b s.memory
  naturals : ∀r,s.naturals r≤M

@[expose] def MainAllPathsRepeatReady (p : Controls) (n D gridBits M : ℕ)
    (s : MachineState actualSubdivisionProgram) : Prop :=
  ∃j nodes,MainAllPathsRepeatState p n D gridBits M j nodes s

theorem main_all_paths_repeat_control (p : Controls) (n D gridBits M : ℕ)
    (s : MachineState actualSubdivisionProgram) (ready : MainAllPathsRepeatReady p n D gridBits M s) :
    RepeatLoopControl actualLocalSplitKernel s D := by
  obtain ⟨j,nodes,h⟩:=ready
  exact ⟨h.pc,h.context.status,h.depth,by rw [h.level];exact h.within,
    h.context.zero,h.context.one,h.context.two,h.context.flag⟩

theorem main_all_paths_repeat_naturals (p : Controls) (n D gridBits M : ℕ)
    (s : MachineState actualSubdivisionProgram) (ready : MainAllPathsRepeatReady p n D gridBits M s) :
    ∀r,s.naturals r≤M := by
  obtain ⟨j,nodes,h⟩:=ready
  exact h.naturals

theorem main_all_paths_repeat_scalar_terminal (p : Controls) (n D gridBits M : ℕ)
    (s : MachineState actualSubdivisionProgram) (ready : MainAllPathsRepeatReady p n D gridBits M s)
    (scalar : s.naturals 8=s.naturals 0) :
    UpperTriangular (MultiplyVM.memoryMatrix n (s.naturals 9) s.memory) := by
  obtain ⟨j,nodes,h⟩:=ready
  have order:s.naturals 0=n:=h.context.order
  have equal:nodes.length=n:=by rw [h.count,order] at scalar;exact scalar
  exact h.terminal ((positive_partition_allScalar_iff nodes n h.partition.positive h.partition.order_sum).2 equal)

theorem main_all_paths_repeat_output_room (p : Controls) (n D gridBits M : ℕ)
    (s : MachineState actualSubdivisionProgram) (ready : MainAllPathsRepeatReady p n D gridBits M s) :
    s.naturals 9+2*n*n≤BFSHeap.base n .output ∧
      s.naturals 54+2*n*n≤BFSHeap.base n .output := by
  obtain ⟨j,nodes,h⟩:=ready
  have addr9:s.naturals 9=(mainRepeatData n p.magnitude j).schur:=h.context.schur
  have addr54:s.naturals 54=(mainRepeatData n p.magnitude j).basis:=h.context.basis
  rw [addr9,addr54]
  exact main_repeat_buffers_before_output n p.magnitude j

theorem main_repeat_protected_exceptional (n : ℕ) (R : ℝ) (j a : ℕ) (ha : a<4*n*n) :
    ProtectedLevelPrefix (mainRepeatData n R j) a := by
  have low (r : BFSHeap.Region) (hr : 0<BFSHeap.slot r) : a<BFSHeap.base n r := by
    have h:=BFSHeap.region_separated n .exceptional r hr
    simp only [BFSHeap.exceptional_base,BFSHeap.exceptional_length,Nat.zero_add] at h
    omega
  have frame:=low .frame (by decide)
  have cells:=low .cells (by decide)
  have marker:=low .markers (by decide)
  have compact:=low .compact (by decide)
  have basis:=low .localBasis (by decide)
  have work:=low .workspace (by decide)
  have scratch:=low .scratch (by decide)
  have snapshot:=low .snapshot (by decide)
  refine ⟨⟨frame,cells,marker,compact,basis,work,scratch⟩,snapshot,?_⟩
  have matrixLow (i : SuffixBuffer) : a<suffixBase (mainRepeatData n R j).toSuffixData i := by
    rw [show mainRepeatData n R j=mainSweepData n R (levelHorizontal j) (levelHorizontal j) from rfl,
      main_suffix_heap_address]
    apply low
    cases h:levelHorizontal j <;> cases i <;> decide
  exact ⟨Or.inl (matrixLow .newBasis),Or.inl (matrixLow .adjoint),
    Or.inl (matrixLow .left),Or.inl (matrixLow .raw),by change a≠BFSHeap.base n .scratch;omega⟩

end SchurFormal.MainVM
