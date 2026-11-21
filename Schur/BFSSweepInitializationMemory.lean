module
public import Schur.BFSSweepLayout
public import Schur.BFSInitializationValue
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

@[expose] def initializedSweepMemory (d : SweepData) (memory : ℕ→BinaryFloat)
    (zero : BinaryFloat) : ℕ→BinaryFloat :=
  let first := fun a => if d.frame ≤ a ∧ a<d.frame+2*d.n*d.n then zero else memory a
  fun a => if d.snapshot ≤ a ∧ a<d.snapshot+2*(d.n+1)
    then first (d.markers+(a-d.snapshot)) else first a

/-- The copy reserves two components per old marker. The logical marker view
uses the first component only. -/
structure SweepInitializationLayout (d : SweepData) extends SweepLayout d.buffers d.n : Prop where
  snapshot : ∀i : SweepBuffer,i≠.snapshot → ∀a,InSweepBuffer d.buffers d.n i a →
    a<d.snapshot ∨ d.snapshot+2*(d.n+1) ≤ a
  separated : CopyVM.Separated (BFSInitializationVM.snapshotConfig d.n d.markers d.snapshot)

theorem initialized_memory_live (d : SweepData) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (layout : SweepInitializationLayout d) (i : SweepBuffer) (hf : i≠.frame) (hs : i≠.snapshot)
    (a : ℕ) (ha : InSweepBuffer d.buffers d.n i a) :
    initializedSweepMemory d memory zero a=memory a := by
  have noFrame := layout.toSweepLayout.outside .frame i (Ne.symm hf) a ha
  have noSnapshot := layout.snapshot i hs a ha
  change a<d.frame ∨ d.frame+2*d.n*d.n ≤ a at noFrame
  simp only [initializedSweepMemory]
  rw [if_neg (by omega),if_neg (by omega)]

theorem initialized_memory_frame (d : SweepData) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (layout : SweepInitializationLayout d) (a : ℕ)
    (ha : d.frame ≤ a ∧ a<d.frame+2*d.n*d.n) :
    initializedSweepMemory d memory zero a=zero := by
  have noSnapshot := layout.snapshot .frame (by decide) a ha
  simp only [initializedSweepMemory]
  rw [if_neg (by omega),if_pos ha]

theorem initialized_memory_snapshot (d : SweepData) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (layout : SweepInitializationLayout d) (i : ℕ) (hi : i ≤ d.n) :
    initializedSweepMemory d memory zero (d.snapshot+i)=memory (d.markers+i) := by
  have noFrame := layout.toSweepLayout.outside .frame .markers (by decide) (d.markers+i)
    (by change d.markers ≤ d.markers+i ∧ d.markers+i<d.markers+(d.n+1);omega)
  change d.markers+i<d.frame ∨ d.frame+2*d.n*d.n ≤ d.markers+i at noFrame
  simp only [initializedSweepMemory]
  rw [if_pos (by omega),Nat.add_sub_cancel_left,if_neg (by omega)]

theorem initialized_sweep_memory (d : SweepData) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (nodes : List BlockNode)
    (layout : SweepInitializationLayout d) (hzero : realValue zero=0)
    (partition : PhysicalPartition memory d.n d.markers d.cells nodes)
    (hS : memoryMatrix d.n d.schur memory=S) (hQ : memoryMatrix d.n d.basis memory=Q) :
    SweepMemory (initializedSweepMemory d memory zero) d.buffers S Q nodes [] nodes 0 := by
  have same (i : SweepBuffer) (hf : i≠.frame) (hs : i≠.snapshot) (a : ℕ)
      (ha : InSweepBuffer d.buffers d.n i a) : initializedSweepMemory d memory zero a=memory a :=
    initialized_memory_live d memory zero layout i hf hs a ha
  refine ⟨partition.positive,partition.order_sum,by simp,by constructor,by simp [BFSPhysical.ValidFrameChildren],
    by simp,?_,?_,?_,?_,?_⟩
  · change PhysicalPartition (initializedSweepMemory d memory zero) d.n d.markers d.cells nodes
    apply physicalPartition_memory_frame memory _ d.n d.markers d.cells nodes partition
    intro a ha
    rcases ha with ha|ha
    · exact same .cells (by decide) (by decide) a ha
    · exact same .markers (by decide) (by decide) a (by change d.markers ≤ a ∧ a<d.markers+(d.n+1);omega)
  · intro i hi
    change realValue (initializedSweepMemory d memory zero (d.snapshot+i))=0 ↔ _
    rw [initialized_memory_snapshot d memory zero layout i hi]
    exact partition.markers i hi
  · exact (memoryMatrix_interval_frame memory _ d.schur
      (fun a hlo hhi=>same .schur (by decide) (by decide) a ⟨hlo,hhi⟩)).trans hS
  · exact (memoryMatrix_interval_frame memory _ d.basis
      (fun a hlo hhi=>same .basis (by decide) (by decide) a ⟨hlo,hhi⟩)).trans hQ
  · funext i j
    have bounds := address_bounds (base:=d.frame) i.isLt j.isLt
    apply Complex.ext
    · change realValue (initializedSweepMemory d memory zero (address d.frame d.n i.val j.val))=0
      rw [initialized_memory_frame d memory zero layout _ (by omega),hzero]
    · change realValue (initializedSweepMemory d memory zero (address d.frame d.n i.val j.val+1))=0
      rw [initialized_memory_frame d memory zero layout _ (by omega),hzero]

end SchurFormal.BFSLevelVM
