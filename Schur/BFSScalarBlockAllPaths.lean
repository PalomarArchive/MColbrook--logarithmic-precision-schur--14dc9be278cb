module
public import Schur.BFSLoadedParentAllPaths
public import Schur.BFSLevelScalarBlock
public import Schur.BFSControlNaturalReset
public import Schur.BFSPhysicalExtreme
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical NativeControl.Compiler MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters:=⟨by change (224:ℕ)≠0;decide⟩

theorem scalar_block_all_paths_bounded {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (layout : SweepStaticLayout d) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 16 (by decide))
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 40=s.naturals 3+node.order) (hFlag : s.naturals 42=0)
    (hOrder : node.order=1) (hused : s.naturals 7≤p.entryCap)
    (M : ℕ) (res : SweepNaturalResources p d M) (hNat : ∀r,s.naturals r≤M)
    (literal : NativeLiteralBound actualLevelProgram M) :
    AllPathParentFrame actualLocalSplitKernel s (runFrom actualLevelProgram A tape s 11) d ∧
      (∀r,(runFrom actualLevelProgram A tape s 11).naturals r≤M) ∧
      (∀u,u≤11→∀r,(runFrom actualLevelProgram A tape s u).naturals r≤M^(2^128)) ∧
      AllPathParentOutcome s (runFrom actualLevelProgram A tape s 11) p d horizontal pre rest node := by
  obtain ⟨_,parentBound⟩:=MarkerPartition.parent_bound s.memory d.n d.markers pre rest node partition
  have startBound:s.naturals 3<d.n:=by rw [hStart];omega
  have size:s.naturals 40-s.naturals 3=1:=by rw [hStop,hOrder];omega
  have execution:=scalar_block_steps actualLocalSplitKernel A tape s hpc ctx.status ctx.zero ctx.one ctx.two hFlag size
  let f:MachineState actualLevelProgram:=scalarBlockAfter actualLocalSplitKernel s
  change runFrom actualLevelProgram A tape s 11=f at execution
  let point:=address d.frame d.n (s.naturals 3) (s.naturals 3)
  have addressBounds:=address_bounds (base:=d.frame) startBound startBound
  have pointIn:InSweepBuffer d.buffers d.n .frame point:=by
    change d.frame≤point ∧point<d.frame+2*d.n*d.n
    dsimp only [point]
    omega
  have memory:f.memory=Function.update s.memory point (s.reals 9):=by
    rw [scalarBlockAfter_memory,ctx.order,ctx.frame]
    dsimp [point,address]
    congr 1
    ring
  have natFrame (r : Fin (actualLevelProgram.extraNaturals+3)) (hr:FixedSweepNatural r.val) :
      f.naturals r=s.naturals r:=by
    dsimp only [FixedSweepNatural] at hr
    have h3:r≠3:=by intro e;have v:=congrArg Fin.val e;change r.val=3 at v;omega
    have h4:r≠4:=by intro e;have v:=congrArg Fin.val e;change r.val=4 at v;omega
    have h5:r≠5:=by intro e;have v:=congrArg Fin.val e;change r.val=5 at v;omega
    have h32:r≠32:=by intro e;have v:=congrArg Fin.val e;change r.val=32 at v;omega
    simp [f,scalarBlockAfter,advanceAfter,scalarFrameAfter,boundaryDecodeAfter,Function.update_apply,h3,h4,h5,h32]
  have control:SweepControlFrame actualLocalSplitKernel s f:=⟨ctx.status,rfl,natFrame,fun _ _=>rfl⟩
  have memoryProtected (i : SweepBuffer) (hi:i≠.frame) (a : ℕ) (ha:InSweepBuffer d.buffers d.n i a) :
      f.memory a=s.memory a:=by
    rw [memory]
    apply Function.update_of_ne
    intro equal
    have out:=layout.sweep.outside .frame i (Ne.symm hi) a ha
    change a<d.frame ∨d.frame+2*d.n*d.n≤a at out
    have boundsPoint: d.frame≤point ∧point<d.frame+2*d.n*d.n:=pointIn
    omega
  have frame:AllPathParentFrame actualLocalSplitKernel s f d:=by
    refine ⟨rfl,fun r hr _=>natFrame r hr,fun _ _=>rfl,?_,?_⟩
    · intro i hi _ _ a ha;exact memoryProtected i hi a ha
    · intro a ha
      rw [memory]
      apply Function.update_of_ne
      have boundsPoint:d.frame≤point ∧point<d.frame+2*d.n*d.n:=pointIn
      intro equal
      have lower:=ha.1
      omega
  have decodedReset:=boundary_decode_natural_reset actualLocalSplitKernel s M hNat
  have addressRoom:((s.naturals 0*s.naturals 3+s.naturals 3)*2)+s.naturals 10≤M:=by
    rw [ctx.order,ctx.frame]
    have room:=res.suffix.buffers .frame
    change d.frame+2*d.n*d.n+1≤M at room
    dsimp only [point,address] at addressBounds
    nlinarith
  have scalarReset:∀r,(scalarFrameAfter actualLocalSplitKernel (boundaryDecodeAfter actualLocalSplitKernel s)).naturals r≤M:=by
    intro r
    simp only [scalarFrameAfter,Function.update_apply]
    split_ifs
    all_goals first
      | exact decodedReset r
      | simpa [boundaryDecodeAfter,Function.update_apply,Fin.ext_iff] using addressRoom
  have endNat:∀r,f.naturals r≤M:=advance_natural_reset actualLocalSplitKernel _ M scalarReset
  have refined:MarkerPartition f.memory d.n d.markers (pre++splitChildren node horizontal 0++rest):=by
    apply MarkerPartition.refined s.memory f.memory d.n d.markers pre rest node horizontal 0 partition
    intro j hj
    rw [memoryProtected .markers (by decide) _ (by
      change d.markers≤d.markers+j ∧d.markers+j<d.markers+(d.n+1);omega)]
    simp only [splitChildren,Fin.val_zero,eq_self_iff_true,ite_true,List.append_assoc,List.singleton_append]
    rw [partitionMarker_replace_order pre rest node ⟨node.order,node.cell.bisect horizontal false⟩ rfl d.n j]
    exact partition.markers j hj
  have fields:=scalarBlockAfter_frame actualLocalSplitKernel s
  have used:f.naturals 7=s.naturals 7:=by
    simp [f,scalarBlockAfter,advanceAfter,scalarFrameAfter,boundaryDecodeAfter,Function.update_apply,
      Fin.ext_iff,show actualLevelProgram.extraNaturals+3=256 from rfl]
  have count:f.naturals 8=s.naturals 8:=by
    simp [f,scalarBlockAfter,advanceAfter,scalarFrameAfter,boundaryDecodeAfter,Function.update_apply,
      Fin.ext_iff,show actualLevelProgram.extraNaturals+3=256 from rfl]
  have result:AllPathParentOutcome s f p d horizontal pre rest node:=by
    refine ⟨ctx.status,?_,Or.inr ⟨0,rfl,?_,?_,?_,?_,?_,?_,refined⟩⟩
    · rw [←execution]
      exact runFrom_storageInvariant actualLevelProgram A tape s storage 11
    · exact fields.2.2.2.2.1.trans hStop
    · simpa only [Fin.val_zero,lt_self_iff_false,false_and,ite_false,Nat.add_zero] using count
    · simpa only [Fin.val_zero,eq_self_iff_true,true_or,ite_true] using used
    · rw [used];exact ⟨le_rfl,hused⟩
    · simp only [used,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      rfl
    · exact SweepContext.control_frame actualLocalSplitKernel s f p d horizontal ctx control
  rw [execution]
  refine ⟨frame,endNat,?_,result⟩
  intro u hu r
  exact runFrom_prefix_naturals_bound A tape s M 128 res.suffix.two literal hNat u (by omega) r

#print axioms scalar_block_all_paths_bounded
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
