module
public import Schur.BFSSourceLevelBody
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem SourceLevelState.state_frame
    (s t : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value : State d.n) (rep : SourceLevelState s p d horizontal value)
    (hs : t.status=.running) (hp : t.precision=s.precision) (hb : t.usedBits=s.usedBits)
    (hm : t.memory=s.memory) (hn : ∀r,t.naturals r=s.naturals r)
    (hr : ∀r,t.reals r=s.reals r) (storage : StorageInvariant t) :
    SourceLevelState t p d horizontal value := by
  have frame : SweepControlFrame actualLocalSplitKernel s t :=
    ⟨hs,hp,fun r _=>hn r,fun r _=>hr r⟩
  refine ⟨SweepContext.control_frame actualLocalSplitKernel s t p d horizontal rep.context frame,
    ?_,?_,?_,hb.trans rep.bits,(hn 7).trans rep.entries,(hn 8).trans rep.count,storage⟩
  · rw [hm];exact rep.partition
  · rw [hm];exact rep.schur
  · rw [hm];exact rep.basis

end SchurFormal.BFSLevelVM
