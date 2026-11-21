module
public import Schur.BFSNonScalarParentAllPaths
public import Schur.BFSScalarBlockAllPaths
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem parent_body_all_paths_bounded {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 16 (by decide))
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 40=s.naturals 3+node.order) (hFlag : s.naturals 42=0)
    (hused : s.naturals 7≤p.entryCap)
    (hcap : ∀r,r≤node.order→s.naturals 7+node.order*r≤p.entryCap→
      s.usedBits+2*p.wordWidth*(node.order*r)≤cap)
    (M : ℕ) (res : SweepNaturalResources p d M) (hNat : ∀r,s.naturals r≤M)
    (hCount : s.naturals 8≤d.n) (literal : NativeLiteralBound actualLevelProgram M) :
    ∃steps,steps≤(p.newtonCount+2)*32768*(node.order+1)^3+
      1024*(node.order+1)^2*(p.wordWidth+p.seriesCount+1)+512*(node.order+1)^2 ∧
      AllPathParentFrame actualLocalSplitKernel s (runFrom actualLevelProgram A tape s steps) d ∧
      (∀r,(runFrom actualLevelProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom actualLevelProgram A tape s u).naturals r≤M^(2^128)) ∧
      AllPathParentOutcome s (runFrom actualLevelProgram A tape s steps) p d horizontal pre rest node := by
  by_cases scalar:node.order=1
  · obtain ⟨frame,natives,through,outcome⟩:=scalar_block_all_paths_bounded A tape s p d horizontal pre rest node
      ctx partition layout storage hpc hStart hStop hFlag scalar hused M res hNat literal
    exact ⟨11,by rw [scalar];omega,frame,natives,through,outcome⟩
  · exact nonscalar_parent_all_paths_bounded A tape s p d horizontal pre rest node ctx partition layout numeric storage
      hpc hStart hStop hFlag scalar hused hcap M res hNat hCount literal

#print axioms parent_body_all_paths_bounded
end SchurFormal.BFSLevelVM
