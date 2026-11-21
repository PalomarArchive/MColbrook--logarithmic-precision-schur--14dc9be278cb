module
public import Schur.BFSAllPathsSweepInvariant
public import Schur.BFSAllPathParentFrame
public import Schur.BFSAllPathsSweepFold
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

structure AllPathsSweepAbort (p:Controls) (s:MachineState actualLevelProgram):Prop where
  pc:s.pc=controlLabel actualLocalSplitKernel 1199 (by decide)
  status:s.status=.running
  precision:s.precision=some p.b
  flag:s.naturals 23=1

theorem all_paths_sweep_with_parent {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (p:Controls) (d:SweepData) (horizontal:Bool)
    (old:List BlockNode) (gridBits M:ℕ) (hM:1≤M)
    (head:∀pre node rest current,
      AllPathsSweepInvariant s current p d horizontal old gridBits M pre (node::rest) →
      ∃steps,steps≤allPathParentBudget p node.order ∧
        let out:=runFrom actualLevelProgram A tape current steps
        AllPathParentFrame actualLocalSplitKernel current out d ∧
        (∀r,out.naturals r≤M) ∧
        (∀t,t≤steps → ∀r,(runFrom actualLevelProgram A tape current t).naturals r≤M^(2^128)) ∧
        (AllPathsSweepAbort p out ∨
          AllPathsSweepInvariant s out p d horizontal old gridBits M (pre++[node]) rest))
    (initial:AllPathsSweepInvariant s s p d horizontal old gridBits M [] old):
    ∃steps,steps≤(p.newtonCount+2)*262144*d.n^3+4096*d.n^2*(p.wordWidth+p.seriesCount+2) ∧
      let out:=runFrom actualLevelProgram A tape s steps
      AllPathParentFrame actualLocalSplitKernel s out d ∧
      (∀r,out.naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom actualLevelProgram A tape s t).naturals r≤M^(2^128)) ∧
      (AllPathsSweepAbort p out ∨
        AllPathsSweepInvariant s out p d horizontal old gridBits M old []):=by
  let I:=fun pre rest current=>AllPathsSweepInvariant s current p d horizontal old gridBits M pre rest
  let Frame:=fun before after=>AllPathParentFrame actualLocalSplitKernel before after d
  obtain ⟨steps,hsteps,frame,endNat,through,outcome⟩:=all_paths_parent_fold A tape
    (fun node=>allPathParentBudget p node.order) M (M^(2^128))
    (Nat.le_self_pow (by decide) M) I (AllPathsSweepAbort p) Frame
    (fun _ _ current _=>AllPathParentFrame.refl actualLocalSplitKernel current d)
    (fun before middle after a b=>AllPathParentFrame.trans actualLocalSplitKernel before middle after d a b)
    (fun _ _ _ h=>h.native) head old [] s initial
  have sumBound:=sum_allPathParentBudget p old d.n initial.snapshot.positive initial.snapshot.order_sum
  refine ⟨steps,hsteps.trans sumBound,frame,endNat,through,?_⟩
  simpa only [List.nil_append] using outcome

end SchurFormal.BFSLevelVM
