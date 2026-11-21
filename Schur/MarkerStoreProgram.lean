module
public import Schur.PartitionMarkerSplit
public import Schur.MatrixMultiplyProgram
public import Schur.ExecutionComposition
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.MarkerStoreVM
open SchurFormal.Operational SubdivisionValue NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false

@[expose] def markerProgram : Program where
  extraLabels := 3
  realRegisters := 1
  extraNaturals := 4
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .naturalArithmetic .add 6 3 4 1
    | 1 => .naturalArithmetic .add 6 6 5 2
    | 2 => .store 6 0 3
    | _ => .halt 0

instance markerProgram_realRegisters_neZero : NeZero markerProgram.realRegisters :=
  ⟨by change (1 : ℕ)≠0; decide⟩

@[expose] def markerAfter (s : MachineState markerProgram) (base start rank : ℕ) :
    MachineState markerProgram :=
  {s with
    pc := 3
    naturals := Function.update s.naturals 6 (base+start+rank)
    memory := Function.update s.memory (base+start+rank) (s.reals 0)}

set_option maxRecDepth 65536 in
theorem marker_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState markerProgram) (base start rank : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hb : s.naturals 3=base) (hstart : s.naturals 4=start) (hr : s.naturals 5=rank) :
    runFrom markerProgram A tape s 3=markerAfter s base start rank := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,markerProgram,naturalOperation,hpc,hs,hb,hstart,hr,markerAfter]

theorem markerAfter_frame (s : MachineState markerProgram) (base start rank : ℕ) :
    (markerAfter s base start rank).pc=3 ∧
      (markerAfter s base start rank).reals=s.reals ∧
      (markerAfter s base start rank).precision=s.precision ∧
      (markerAfter s base start rank).usedBits=s.usedBits ∧
      (markerAfter s base start rank).status=s.status := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem markerAfter_naturals_reset (s : MachineState markerProgram) (base start rank M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hcap : base+start+rank ≤ M) :
    ∀r,(markerAfter s base start rank).naturals r ≤ M := by
  intro r
  simp only [markerAfter,Function.update_apply]
  split_ifs <;> first | exact hcap | exact h r

theorem marker_program_split {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState markerProgram) (base n : ℕ)
    (pre post : List BlockNode) (node lower upper : BlockNode) (rank : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.naturals 3=base)
    (hstart : s.naturals 4=(pre.map BlockNode.order).sum) (hr : s.naturals 5=rank)
    (hlo : lower.order=rank) (hhi : upper.order=node.order-rank)
    (hrpos : 0 < rank) (hrm : rank < node.order) (hone : realValue (s.reals 0)≠0)
    (hmarkers : ∀i,i ≤ n →
      (realValue (s.memory (base+i))=0 ↔ partitionMarker (pre++node::post) n i=false)) :
    ∀i,i ≤ n →
      (realValue ((runFrom markerProgram A tape s 3).memory (base+i))=0 ↔
        partitionMarker (pre++lower::upper::post) n i=false) := by
  rw [marker_steps A tape s base (pre.map BlockNode.order).sum rank hpc hs hb hstart hr]
  exact marker_store_split s.memory base n pre post node lower upper rank hlo hhi hrpos hrm (s.reals 0) hone hmarkers

theorem marker_prefix_avoids_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState markerProgram) (base start rank : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hb : s.naturals 3=base) (hstart : s.naturals 4=start) (hr : s.naturals 5=rank) :
    ∀t,t < 3 → (runFrom markerProgram A tape s t).pc≠3 := by
  have hActive : (runFrom markerProgram A tape s 3).status=.running := by
    rw [marker_steps A tape s base start rank hpc hs hb hstart hr]
    exact hs
  exact runFrom_prefix_avoids_halt A tape s 3 hActive 3 0 rfl
end SchurFormal.MarkerStoreVM
