module
public import Schur.BFSSuffixNormalValue
public import Schur.BFSLevelSuffixBounds
public import Schur.BFSMarkerPartition
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_all_paths_bounded_value {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState (levelProgram k)) (b M:ℕ) (p:SuffixData)
    (ctx:SuffixContext k s b p) (layout:SuffixLayout p) (hb:2≤b) (storage:StorageInvariant s)
    (hpc:s.pc=controlLabel k 1100 (by decide)) (res:SuffixNaturalResources p M)
    (literal:NativeControl.Compiler.NativeLiteralBound (levelProgram k) M) (hNat:∀r,s.naturals r≤M)
    (nodes:List BlockNode) (partition:MarkerPartition s.memory p.n p.markers nodes):
    let view:=fun i=>MultiplyVM.memoryMatrix p.n (suffixBase p i) s.memory
    ∃steps≤512*(p.n+1)^3,
      let out:=runFrom (levelProgram k) A tape s steps
      SuffixTotalReturn k s out b p ∧
      (∀r,out.naturals r≤M) ∧ (∀t,t≤steps → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24)) ∧
      (out.naturals 23=0 → SuffixValueReturn k s out b p
        (roundedMatrixMul b (view .basis) (view .frame))
        (maskedValue nodes (roundedMatrixMul b (roundedMatrixMul b (star (view .frame)) (view .schur)) (view .frame)))):=by
  obtain ⟨steps,hsteps,total,endNat,through⟩:=suffix_entry_natural_bounds k A tape s b M p ctx layout hb storage hpc res literal hNat
  refine ⟨steps,hsteps,total,endNat,through,?_⟩
  intro normal
  apply suffix_normal_value k A tape s b p steps ctx layout hb storage hpc total.pc total.status normal
    (fun i=>MultiplyVM.memoryMatrix p.n (suffixBase p i) s.memory) (fun _=>rfl) nodes partition.order_sum
  intro j hj
  have marker:=partition.markers j hj.le
  rw [partitionMarker_before_end nodes p.n j hj] at marker
  exact marker

theorem suffix_masked_return_terminal (k:LocalSplitKernel)
    (initial current:MachineState (levelProgram k)) (b:ℕ) (p:SuffixData)
    (nodes:List BlockNode) (Q raw:Matrix (Fin p.n) (Fin p.n) ℂ)
    (ret:SuffixValueReturn k initial current b p Q (maskedValue nodes raw))
    (scalar:allScalar nodes=true):
    UpperTriangular (MultiplyVM.memoryMatrix p.n (current.naturals 9) current.memory):=by
  rw [ret.schurPointer,ret.schurValue]
  intro i j hji
  exact maskedValue_upperTriangular nodes raw scalar i j hji

end SchurFormal.BFSLevelVM
