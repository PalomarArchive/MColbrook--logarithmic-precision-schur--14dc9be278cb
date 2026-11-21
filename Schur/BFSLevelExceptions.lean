module
public import Schur.BFSLevelCounterFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem boundary_failure_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 16 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hflag : s.naturals 42≠0) :
    runFrom (levelProgram k) A tape s 2=exceptionFlagAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,exceptionFlagAfter]

theorem numerical_failure_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hflag : s.naturals 198≠0) :
    runFrom (levelProgram k) A tape s 2=exceptionFlagAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,exceptionFlagAfter]

@[expose] def rankExceptionAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc:=controlLabel k 1199 (by decide)
    naturals:=Function.update (Function.update s.naturals 6 (s.naturals 196)) 23 1}

theorem rank_failure_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hflag : s.naturals 198=0) (hrank : s.naturals 5<s.naturals 196) :
    runFrom (levelProgram k) A tape s 4=rankExceptionAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,naturalOperation,hpc,hs,hz,hflag,hrank,
    rankExceptionAfter,Function.update_apply,Fin.ext_iff]
  all_goals try funext r
  all_goals simp_all [Function.update_apply,Fin.ext_iff]

theorem rankExceptionAfter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    (rankExceptionAfter k s).status=s.status ∧ (rankExceptionAfter k s).precision=s.precision ∧
      (rankExceptionAfter k s).usedBits=s.usedBits ∧ (rankExceptionAfter k s).memory=s.memory ∧
      (rankExceptionAfter k s).reals=s.reals ∧ (rankExceptionAfter k s).naturals 23=1 ∧
      CounterFrame k s (rankExceptionAfter k s) := by
  simp [rankExceptionAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
