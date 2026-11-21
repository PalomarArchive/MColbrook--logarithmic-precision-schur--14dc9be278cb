module
public import Schur.BFSHeapLayout
public import Schur.BFSInitializationValue
public import Schur.CopyIntervals
public section
namespace SchurFormal.BFSHeap
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

@[expose] def initializationMemory (n : ℕ) (memory : ℕ→BinaryFloat) (zero : BinaryFloat) : ℕ→BinaryFloat :=
  let first := fun a=>if base n .frame ≤ a ∧ a<base n .frame+2*n*n then zero else memory a
  fun a=>if base n .snapshot ≤ a ∧ a<base n .snapshot+2*(n+1)
    then first (base n .markers+(a-base n .snapshot)) else first a

theorem snapshot_copy_separated (n : ℕ) :
    CopyVM.Separated (BFSInitializationVM.snapshotConfig n (base n .markers) (base n .snapshot)) := by
  apply CopyVM.separated_of_source_before_target
  · simp [BFSInitializationVM.snapshotConfig]
  · have h := region_separated n .markers .snapshot (by decide)
    simpa [BFSInitializationVM.snapshotConfig,length] using h

theorem initialization_fixed_memory {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState BFSInitializationVM.initializationProgram) (n : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hn : s.naturals 0=n)
    (hf : s.naturals 4=base n .frame) (hm : s.naturals 5=base n .markers)
    (ht : s.naturals 6=base n .snapshot) :
    (runFrom BFSInitializationVM.initializationProgram A tape s (8*n*n+24*n+50)).memory=
      initializationMemory n s.memory (s.reals 0) := by
  have h := BFSInitializationVM.initialization_entry_memory A tape s n
    (base n .frame) (base n .markers) (base n .snapshot) hpc hs hn hf hm ht (snapshot_copy_separated n)
  exact h

theorem initializationMemory_frame (n : ℕ) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (a : ℕ) (ha : Contains n .frame a) : initializationMemory n memory zero a=zero := by
  have hs : ¬Contains n .snapshot a := regions_disjoint n .frame .snapshot (by decide) a ha
  simp only [Contains,length] at ha hs
  simp only [initializationMemory,ite_eq_right hs,ite_eq_left ha]

theorem initializationMemory_snapshot (n : ℕ) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (j : ℕ) (hj : j<2*(n+1)) :
    initializationMemory n memory zero (base n .snapshot+j)=memory (base n .markers+j) := by
  have hs : Contains n .snapshot (base n .snapshot+j) := by
    constructor
    · omega
    · change base n .snapshot+j<base n .snapshot+2*(n+1)
      omega
  have hm : Contains n .markers (base n .markers+j) := by
    constructor
    · omega
    · change base n .markers+j<base n .markers+2*(n+1)
      omega
  have hf : ¬Contains n .frame (base n .markers+j) := regions_disjoint n .markers .frame (by decide) _ hm
  simp only [Contains,length] at hs hf
  simp only [initializationMemory,ite_eq_left hs,Nat.add_sub_cancel_left,ite_eq_right hf]

theorem initializationMemory_outside (n : ℕ) (memory : ℕ→BinaryFloat) (zero : BinaryFloat)
    (r : Region) (hf : r≠.frame) (hs : r≠.snapshot) (a : ℕ) (ha : Contains n r a) :
    initializationMemory n memory zero a=memory a := by
  have hframe := regions_disjoint n r .frame hf a ha
  have hsnapshot := regions_disjoint n r .snapshot hs a ha
  simp only [Contains,length] at hframe hsnapshot
  simp only [initializationMemory,ite_eq_right hsnapshot,ite_eq_right hframe]

end SchurFormal.BFSHeap
