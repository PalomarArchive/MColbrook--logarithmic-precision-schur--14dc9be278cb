module
public import Schur.BFSSweepLayout
public import Schur.BFSSweepNumerics
public import Schur.BFSHeapLayout
public import Schur.RequestedVMHypotheses
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSPhysical ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

@[expose] def mainSweepRegion (ss qs:Bool):SweepBuffer→BFSHeap.Region
  | .schur=>if ss then .raw else .schur
  | .basis=>if qs then .newBasis else .basis
  | .frame=>.frame
  | .cells=>.cells
  | .markers=>.markers
  | .snapshot=>.snapshot

@[expose] def mainSweepData (n:ℕ) (R:ℝ) (ss qs:Bool):SweepData where
  n:=n
  schur:=BFSHeap.base n (if ss then .raw else .schur)
  frame:=BFSHeap.base n .frame
  markers:=BFSHeap.base n .markers
  scratch:=BFSHeap.base n .scratch
  left:=BFSHeap.base n .left
  raw:=BFSHeap.base n (if ss then .schur else .raw)
  basis:=BFSHeap.base n (if qs then .newBasis else .basis)
  newBasis:=BFSHeap.base n (if qs then .basis else .newBasis)
  adjoint:=BFSHeap.base n .adjoint
  R:=R
  snapshot:=BFSHeap.base n .snapshot
  cells:=BFSHeap.base n .cells
  compact:=BFSHeap.base n .compact
  localBasis:=BFSHeap.base n .localBasis
  workspace:=BFSHeap.base n .workspace

theorem main_sweep_region_injective (ss qs:Bool):Function.Injective (mainSweepRegion ss qs):=by
  intro i j hh
  cases ss <;> cases qs <;> cases i <;> cases j <;> simp_all [mainSweepRegion]

theorem main_sweep_base (n:ℕ) (R:ℝ) (ss qs:Bool) (i:SweepBuffer):
    sweepBase (mainSweepData n R ss qs).buffers i=BFSHeap.base n (mainSweepRegion ss qs i):=by
  cases i <;> simp only [sweepBase,SweepData.buffers,mainSweepData,mainSweepRegion]

theorem main_sweep_length (n:ℕ) (ss qs:Bool) (i:SweepBuffer):
    sweepLength n i≤BFSHeap.length n (mainSweepRegion ss qs i):=by
  cases ss <;> cases qs <;> cases i <;> simp [mainSweepRegion,sweepLength,BFSHeap.length] <;> omega

theorem main_sweep_buffer_contains (n:ℕ) (R:ℝ) (ss qs:Bool) (i:SweepBuffer) (a:ℕ)
    (ha:InSweepBuffer (mainSweepData n R ss qs).buffers n i a):
    BFSHeap.Contains n (mainSweepRegion ss qs i) a:=by
  have hlen:=main_sweep_length n ss qs i
  rw [InSweepBuffer,main_sweep_base] at ha
  exact ⟨ha.1,ha.2.trans_le (Nat.add_le_add_left hlen _)⟩

theorem main_sweep_layout (n:ℕ) (R:ℝ) (ss qs:Bool):
    SweepLayout (mainSweepData n R ss qs).buffers n:=by
  constructor
  intro i j hij
  have hregions:mainSweepRegion ss qs i≠mainSweepRegion ss qs j:=
    fun hh=>hij (main_sweep_region_injective ss qs hh)
  have hslots:BFSHeap.slot (mainSweepRegion ss qs i)≠BFSHeap.slot (mainSweepRegion ss qs j):=
    fun hh=>hregions (BFSHeap.slot_injective hh)
  rw [main_sweep_base,main_sweep_base]
  rcases lt_or_gt_of_ne hslots with hh|hh
  · left
    exact (Nat.add_le_add_left (main_sweep_length n ss qs i) _).trans
      (BFSHeap.region_separated n _ _ hh)
  · right
    exact (Nat.add_le_add_left (main_sweep_length n ss qs j) _).trans
      (BFSHeap.region_separated n _ _ hh)

theorem main_sweep_region_private (ss qs:Bool) (i:SweepBuffer) (r:BFSHeap.Region)
    (hr:r=.compact ∨ r=.localBasis ∨ r=.workspace ∨ r=.scratch):mainSweepRegion ss qs i≠r:=by
  rcases hr with rfl|rfl|rfl|rfl <;> cases ss <;> cases qs <;> cases i <;> simp [mainSweepRegion]

theorem main_sweep_private_outside (n:ℕ) (R:ℝ) (ss qs:Bool) (i:SweepBuffer) (a:ℕ)
    (ha:InSweepBuffer (mainSweepData n R ss qs).buffers n i a) (r:BFSHeap.Region)
    (hr:r=.compact ∨ r=.localBasis ∨ r=.workspace ∨ r=.scratch):
    a<BFSHeap.base n r ∨ BFSHeap.base n r+BFSHeap.length n r≤a:=by
  have hb:=main_sweep_buffer_contains n R ss qs i a ha
  have hout:=BFSHeap.regions_disjoint n (mainSweepRegion ss qs i) r
    (main_sweep_region_private ss qs i r hr) a hb
  unfold BFSHeap.Contains at hout
  omega

theorem main_sweep_kernel_layout (n:ℕ) (R:ℝ) (ss qs:Bool):
    SweepKernelLayout (mainSweepData n R ss qs).buffers n
      (BFSHeap.base n .compact) (BFSHeap.base n .localBasis) (BFSHeap.base n .workspace) (BFSHeap.base n .scratch):=by
  constructor
  · intro i a ha
    exact main_sweep_private_outside n R ss qs i a ha .compact (Or.inl rfl)
  · intro i a ha
    exact main_sweep_private_outside n R ss qs i a ha .localBasis (Or.inr (Or.inl rfl))
  · intro i a ha
    have hout:=main_sweep_private_outside n R ss qs i a ha .workspace (Or.inr (Or.inr (Or.inl rfl)))
    have henv:LocalSplitWorkspace.envelope (BFSHeap.base n .workspace) n≤
        BFSHeap.base n .workspace+BFSHeap.length n .workspace:=by
      dsimp [LocalSplitWorkspace.envelope,BFSHeap.length,BFSHeap.stride]
      omega
    rcases hout with hh|hh
    · exact Or.inl hh
    · exact Or.inr (henv.trans hh)
  · intro i a ha
    have hout:=main_sweep_private_outside n R ss qs i a ha .scratch (Or.inr (Or.inr (Or.inr rfl)))
    change a<BFSHeap.base n .scratch ∨ BFSHeap.base n .scratch+1≤a at hout
    omega

theorem main_sweep_static_layout (n:ℕ) (R:ℝ) (ss qs:Bool):
    SweepStaticLayout (mainSweepData n R ss qs):=by
  refine ⟨main_sweep_layout n R ss qs,main_sweep_kernel_layout n R ss qs,?_,?_,?_,?_,?_⟩
  · cases ss <;> exact BFSHeap.region_separated n _ _ (by decide)
  · exact BFSHeap.region_separated n _ _ (by decide)
  · exact BFSHeap.region_separated n _ _ (by decide)
  · exact BFSHeap.region_separated n _ _ (by decide)
  · exact BFSHeap.region_separated n _ _ (by decide)

theorem main_requested_sweep_numerics (n kd kp b:ℕ) (hv:Valid n kd kp)
    (hb:requestedPrecision n kd kp≤b):
    SweepNumerics (SubdivisionValue.requestedSubdivisionControls n kd kp b) n:=by
  have h:=requested_vm_hypotheses n kd kp n b hv hv.1 le_rfl hb
  have hell:1≤(requestParameters n kd kp).ell:=by have:=h.endpoint;omega
  have hseries:1≤(requestParameters n kd kp).J:=by have:=h.series;omega
  exact ⟨h.precision,h.small,h.decode,hell,h.uniform,h.word,hseries,h.scaled⟩

end SchurFormal.MainVM
