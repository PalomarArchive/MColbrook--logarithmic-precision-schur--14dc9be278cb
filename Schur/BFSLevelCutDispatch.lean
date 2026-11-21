module
public import Schur.BFSLevelBranches
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem cut_trivial_dispatch {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 143 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hphase : s.naturals 25=0) :
    runFrom (levelProgram k) A tape s 1={s with pc:=controlLabel k 26 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hphase]

theorem cut_first_dispatch {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 143 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (hphase : s.naturals 25=1) :
    runFrom (levelProgram k) A tape s 2={s with pc:=controlLabel k 145 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,hphase]

theorem cut_second_dispatch {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 143 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (hphase : s.naturals 25=2) :
    runFrom (levelProgram k) A tape s 2={s with pc:=controlLabel k 148 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,hphase]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
