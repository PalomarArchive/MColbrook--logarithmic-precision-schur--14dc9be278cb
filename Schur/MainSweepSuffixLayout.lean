module
public import Schur.MainSweepHeapResources
public import Schur.BFSLevelSuffixTotalFrame
public import Schur.BFSSweepInitializationMemory
public import Schur.BFSHeapInitialization
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_suffix_region_injective (ss qs : Bool) :
    Function.Injective (main_suffix_heap_region ss qs) := by
  intro i j hij
  cases ss <;> cases qs <;> cases i <;> cases j <;>
    simp_all [main_suffix_heap_region]

theorem main_suffix_region_length (n : ℕ) (ss qs : Bool) (i : SuffixBuffer) :
    BFSHeap.length n (main_suffix_heap_region ss qs i)=2*n*n := by
  cases ss <;> cases qs <;> cases i <;> rfl

theorem main_suffix_region_before_private (ss qs : Bool) (i : SuffixBuffer)
    (r : BFSHeap.Region) (hr : r=.cells ∨ r=.markers ∨ r=.snapshot ∨ r=.scratch) :
    BFSHeap.slot (main_suffix_heap_region ss qs i)<BFSHeap.slot r := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    cases ss <;> cases qs <;> cases i <;> decide

theorem main_sweep_suffix_layout (n : ℕ) (R : ℝ) (ss qs : Bool) :
    SuffixLayout (mainSweepData n R ss qs).toSuffixData := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij
    have hne : BFSHeap.slot (main_suffix_heap_region ss qs i)≠
        BFSHeap.slot (main_suffix_heap_region ss qs j) :=
      fun he=>hij (main_suffix_region_injective ss qs (BFSHeap.slot_injective he))
    rw [main_suffix_heap_address,main_suffix_heap_address]
    change BFSHeap.base n _+2*n*n≤BFSHeap.base n _ ∨ BFSHeap.base n _+2*n*n≤BFSHeap.base n _
    rcases lt_or_gt_of_ne hne with h | h
    · left
      simpa only [main_suffix_region_length] using BFSHeap.region_separated n _ _ h
    · right
      simpa only [main_suffix_region_length] using BFSHeap.region_separated n _ _ h
  · intro i
    rw [main_suffix_heap_address]
    change BFSHeap.base n _+2*n*n≤BFSHeap.base n .scratch
    simpa only [main_suffix_region_length] using BFSHeap.region_separated n _ .scratch
      (main_suffix_region_before_private ss qs i .scratch (Or.inr (Or.inr (Or.inr rfl))))
  · exact BFSHeap.region_separated n .frame .adjoint (by decide)
  · intro i
    right
    rw [main_suffix_heap_address]
    change BFSHeap.base n _+2*n*n≤BFSHeap.base n .markers
    simpa only [main_suffix_region_length] using BFSHeap.region_separated n _ .markers
      (main_suffix_region_before_private ss qs i .markers (Or.inr (Or.inl rfl)))
  · have h:=BFSHeap.region_separated n .markers .scratch (by decide)
    change BFSHeap.base n .markers+n≤BFSHeap.base n .scratch
    change BFSHeap.base n .markers+2*(n+1)≤BFSHeap.base n .scratch at h
    omega

theorem main_sweep_private_suffix_outside (n : ℕ) (R : ℝ) (ss qs : Bool)
    (r : BFSHeap.Region) (hr : r=.cells ∨ r=.markers ∨ r=.snapshot)
    (a : ℕ) (ha : BFSHeap.Contains n r a) :
    SuffixOutside (mainSweepData n R ss qs).toSuffixData a := by
  have hr4 : r=.cells ∨ r=.markers ∨ r=.snapshot ∨ r=.scratch := by
    rcases hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have outside (i : SuffixBuffer) :
      a<suffixBase (mainSweepData n R ss qs).toSuffixData i ∨
      suffixBase (mainSweepData n R ss qs).toSuffixData i+2*n*n≤a := by
    right
    rw [main_suffix_heap_address]
    have h:=BFSHeap.region_separated n _ r
      (main_suffix_region_before_private ss qs i r hr4)
    rw [main_suffix_region_length] at h
    exact h.trans ha.1
  refine ⟨outside .newBasis,outside .adjoint,outside .left,outside .raw,?_⟩
  change a≠BFSHeap.base n .scratch
  have hne : r≠BFSHeap.Region.scratch := by
    rcases hr with rfl | rfl | rfl <;> intro h <;> cases h
  have dis:=BFSHeap.regions_disjoint n r .scratch hne a ha
  intro he
  apply dis
  simp only [BFSHeap.Contains,BFSHeap.length,he]
  omega

theorem main_sweep_cells_suffix_outside (n : ℕ) (R : ℝ) (ss qs : Bool) (a : ℕ)
    (ha : (mainSweepData n R ss qs).cells≤a)
    (hb : a<(mainSweepData n R ss qs).cells+4*n) :
    SuffixOutside (mainSweepData n R ss qs).toSuffixData a :=
  main_sweep_private_suffix_outside n R ss qs .cells (Or.inl rfl) a ⟨ha,hb⟩

theorem main_sweep_marker_suffix_outside (n : ℕ) (R : ℝ) (ss qs : Bool)
    (j : ℕ) (hj : j≤n) :
    SuffixOutside (mainSweepData n R ss qs).toSuffixData ((mainSweepData n R ss qs).markers+j) := by
  apply main_sweep_private_suffix_outside n R ss qs .markers (Or.inr (Or.inl rfl))
  change BFSHeap.base n .markers≤BFSHeap.base n .markers+j ∧
    BFSHeap.base n .markers+j<BFSHeap.base n .markers+2*(n+1)
  omega

theorem main_sweep_snapshot_suffix_outside (n : ℕ) (R : ℝ) (ss qs : Bool)
    (j : ℕ) (hj : j≤n) :
    SuffixOutside (mainSweepData n R ss qs).toSuffixData ((mainSweepData n R ss qs).snapshot+j) := by
  apply main_sweep_private_suffix_outside n R ss qs .snapshot (Or.inr (Or.inr rfl))
  change BFSHeap.base n .snapshot≤BFSHeap.base n .snapshot+j ∧
    BFSHeap.base n .snapshot+j<BFSHeap.base n .snapshot+2*(n+1)
  omega

theorem main_sweep_initialization_layout (n : ℕ) (R : ℝ) (ss qs : Bool) :
    SweepInitializationLayout (mainSweepData n R ss qs) := by
  refine ⟨main_sweep_layout n R ss qs,?_,?_⟩
  · intro i hi a ha
    have privateContains:=main_sweep_buffer_contains n R ss qs i a ha
    have neq : mainSweepRegion ss qs i≠BFSHeap.Region.snapshot := by
      cases ss <;> cases qs <;> cases i <;> simp_all [mainSweepRegion]
    have dis:=BFSHeap.regions_disjoint n _ .snapshot neq a privateContains
    change a<BFSHeap.base n .snapshot ∨ BFSHeap.base n .snapshot+2*(n+1)≤a
    change ¬(BFSHeap.base n .snapshot≤a ∧ a<BFSHeap.base n .snapshot+2*(n+1)) at dis
    omega
  · exact BFSHeap.snapshot_copy_separated n

end SchurFormal.MainVM
