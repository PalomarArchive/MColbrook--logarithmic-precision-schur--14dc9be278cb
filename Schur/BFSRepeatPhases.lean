module
public import Schur.BFSRepeatControls
public section
namespace SchurFormal.BFSRepeatVM
open SchurFormal.Operational SchurFormal.BFSLevelVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

@[expose] def initializeAfter (k : LocalSplitKernel) (s : MachineState (repeatProgram k)) : MachineState (repeatProgram k) :=
  {s with
    pc:=repeatLabel k 4 (by decide)
    naturals:=Function.update (Function.update (Function.update (Function.update s.naturals 23 0) 29 2) 30 0) 31 1}

theorem initialize_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 0 (by decide)) (hs : s.status=.running) :
    runFrom (repeatProgram k) A tape s 4=initializeAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,initializeAfter]

@[expose] def scalarTestAfter (k : LocalSplitKernel) (s : MachineState (repeatProgram k)) : MachineState (repeatProgram k) :=
  {s with pc:=if s.naturals 8=s.naturals 0 then repeatLabel k 19 (by decide) else repeatLabel k 5 (by decide)}

theorem scalar_test_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 4 (by decide)) (hs : s.status=.running) :
    runFrom (repeatProgram k) A tape s 1=scalarTestAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,scalarTestAfter]
  all_goals split_ifs <;> rfl

@[expose] def depthTestAfter (k : LocalSplitKernel) (s : MachineState (repeatProgram k)) : MachineState (repeatProgram k) :=
  {s with pc:=if s.naturals 58<s.naturals 59 then repeatLabel k 6 (by decide) else repeatLabel k 18 (by decide)}

theorem depth_test_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 5 (by decide)) (hs : s.status=.running) :
    runFrom (repeatProgram k) A tape s 1=depthTestAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,depthTestAfter]
  all_goals split_ifs <;> rfl

@[expose] def levelEntryAfter (k : LocalSplitKernel) (s : MachineState (repeatProgram k)) : MachineState (repeatProgram k) :=
  {s with pc:=repeatLabel k 20 (by decide),naturals:=Function.update s.naturals 22 (s.naturals 58%2)}

theorem level_entry_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 6 (by decide)) (hs : s.status=.running)
    (h2 : s.naturals 29=2) :
    runFrom (repeatProgram k) A tape s 2=levelEntryAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,naturalOperation,hpc,hs,h2,levelEntryAfter]

@[expose] def continueAfter (k : LocalSplitKernel) (s : MachineState (repeatProgram k)) : MachineState (repeatProgram k) :=
  {s with pc:=repeatLabel k 4 (by decide),naturals:=Function.update s.naturals 58 (s.naturals 58+1)}

theorem continue_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 10 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (hflag : s.naturals 23=0) :
    runFrom (repeatProgram k) A tape s 2=continueAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,naturalOperation,hpc,hs,hz,h1,hflag,continueAfter]

@[expose] def rejectAfter (k : LocalSplitKernel) (s : MachineState (repeatProgram k)) : MachineState (repeatProgram k) :=
  {s with pc:=repeatLabel k 19 (by decide),naturals:=Function.update s.naturals 23 1}

theorem depth_reject_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 5 (by decide)) (hs : s.status=.running)
    (hcap : s.naturals 59≤s.naturals 58) :
    runFrom (repeatProgram k) A tape s 2=rejectAfter k s := by
  have hnot : ¬s.naturals 58<s.naturals 59 := by omega
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hnot,rejectAfter]

theorem exception_return_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k)) (hpc : s.pc=repeatLabel k 10 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (hflag : s.naturals 23≠0) :
    runFrom (repeatProgram k) A tape s 1={s with pc:=repeatLabel k 19 (by decide)} := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag]

end SchurFormal.BFSRepeatVM
