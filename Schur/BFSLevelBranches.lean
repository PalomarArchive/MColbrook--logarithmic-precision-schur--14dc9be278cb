module
public import Schur.BFSLevelLiteralArithmetic
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 262144
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def loopTestAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) : MachineState (levelProgram k) :=
  {s with pc := if s.naturals 3<s.naturals 0 then controlLabel k 13 (by decide) else controlLabel k 1100 (by decide)}

theorem loop_test_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 12 (by decide)) (hs : s.status=.running) :
    runFrom (levelProgram k) A tape s 1=loopTestAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,hpc,hs,loopTestAfter]
  all_goals try funext r
  all_goals simp_all [Function.update_apply,Fin.ext_iff]
  all_goals split_ifs <;> simp_all

@[expose] def boundaryDecodeAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) : MachineState (levelProgram k) :=
  {s with
    pc := if s.naturals 40-s.naturals 3=1 then controlLabel k 20 (by decide) else controlLabel k 30 (by decide)
    naturals := Function.update (Function.update s.naturals 4 (s.naturals 40)) 5 (s.naturals 40-s.naturals 3)}

theorem boundary_decode_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 16 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (hflag : s.naturals 42=0) :
    runFrom (levelProgram k) A tape s 4=boundaryDecodeAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,hflag,boundaryDecodeAfter]
  all_goals try funext r
  all_goals simp_all [Function.update_apply,Fin.ext_iff]
  all_goals split_ifs <;> simp_all

@[expose] def numericalDecodeAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) : MachineState (levelProgram k) :=
  {s with
    pc := if s.naturals 197=0 then controlLabel k 90 (by decide) else controlLabel k 79 (by decide)
    naturals := Function.update (Function.update s.naturals 6 (s.naturals 196)) 7 (s.naturals 199)}

theorem numerical_decode_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hflag : s.naturals 198=0)
    (hrank : s.naturals 196≤s.naturals 5) :
    runFrom (levelProgram k) A tape s 5=numericalDecodeAfter k s := by
  have hnlt : ¬s.naturals 5<s.naturals 196 := by omega
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,hflag,hnlt,numericalDecodeAfter]
  all_goals try funext r
  all_goals simp_all [Function.update_apply,Fin.ext_iff]
  all_goals split_ifs <;> simp_all

@[expose] def trivialCutAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) (lower : ℕ) : MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 140 (by decide)
    naturals := Function.update (Function.update (Function.update s.naturals 36 lower) 25 0) 38 (s.naturals 3)}

theorem zero_rank_cut_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hrank : s.naturals 6=0) :
    runFrom (levelProgram k) A tape s 4=trivialCutAfter k s 0 := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,hrank,trivialCutAfter]

theorem full_rank_cut_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hrank : s.naturals 6=s.naturals 5) (hpos : s.naturals 6≠0) :
    runFrom (levelProgram k) A tape s 5=trivialCutAfter k s 1 := by
  have hnonzero : s.naturals 5≠0 := fun h=>hpos (hrank.trans h)
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,hrank,hnonzero,trivialCutAfter]

theorem nontrivial_rank_cut_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hzero : s.naturals 6≠0) (hfull : s.naturals 6≠s.naturals 5) :
    runFrom (levelProgram k) A tape s 2={s with pc:=controlLabel k 110 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,hzero,hfull]

theorem copy_extract_dispatch {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 190 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hphase : s.naturals 24=0) :
    runFrom (levelProgram k) A tape s 1={s with pc:=controlLabel k 41 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,hpc,hs,hz,hphase]

theorem copy_frame_dispatch {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 190 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (hphase : s.naturals 24=1) :
    runFrom (levelProgram k) A tape s 2={s with pc:=controlLabel k 101 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,hpc,hs,hz,h1,hphase]

theorem copy_cells_dispatch {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 190 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (hphase : s.naturals 24=2) :
    runFrom (levelProgram k) A tape s 2={s with pc:=controlLabel k 126 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,hpc,hs,hz,h1,hphase]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
