module
public import Schur.BFSLevelLiteralArithmetic
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def startAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 12 (by decide)
    naturals := Function.update (s.naturals) 3 (0)}

theorem start_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 11 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 1=startAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,startAfter]
  all_goals rfl

@[expose] def boundarySetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 300 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 32 (s.naturals 0)) 35 (s.naturals 12)) 36 (s.naturals 3)}

theorem boundarySetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 13 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=boundarySetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,boundarySetupAfter]
  all_goals rfl

@[expose] def scalarFrameAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 26 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 32 ((s.naturals 0*s.naturals 3))) 32 (((s.naturals 0*s.naturals 3)+s.naturals 3))) 32 ((((s.naturals 0*s.naturals 3)+s.naturals 3)*2))) 32 (((((s.naturals 0*s.naturals 3)+s.naturals 3)*2)+s.naturals 10))
    memory := Function.update (s.memory) (((((s.naturals 0*s.naturals 3)+s.naturals 3)*2)+s.naturals 10)) (s.reals 9)}

theorem scalarFrame_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 20 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 5=scalarFrameAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,scalarFrameAfter]
  all_goals rfl

@[expose] def advanceAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 12 (by decide)
    naturals := Function.update (s.naturals) 3 (s.naturals 4)}

theorem advance_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 26 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 2=advanceAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,advanceAfter]
  all_goals rfl

@[expose] def extractSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 330 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (s.naturals) 35 (s.naturals 5)) 36 (s.naturals 5)) 37 (s.naturals 9)) 38 (s.naturals 14)) 39 (s.naturals 0)) 40 (s.naturals 5)) 41 (s.naturals 3)) 42 (s.naturals 3)) 43 (0)) 44 (0)) 24 (0)}

theorem extractSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 30 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 11=extractSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,extractSetupAfter]
  all_goals rfl

@[expose] def cellLoadAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 380 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (s.naturals) 32 ((s.naturals 3*2))) 32 (((s.naturals 3*2)*2))) 32 ((((s.naturals 3*2)*2)+s.naturals 13))) 32 (((((s.naturals 3*2)*2)+s.naturals 13)+1))) 32 ((((((s.naturals 3*2)*2)+s.naturals 13)+1)+1))) 32 (((((((s.naturals 3*2)*2)+s.naturals 13)+1)+1)+1))) 35 (s.naturals 22)
    reals := Function.update (Function.update (Function.update (Function.update (s.reals) 0 (s.memory ((((s.naturals 3*2)*2)+s.naturals 13)))) 1 (s.memory (((((s.naturals 3*2)*2)+s.naturals 13)+1)))) 2 (s.memory ((((((s.naturals 3*2)*2)+s.naturals 13)+1)+1)))) 3 (s.memory (((((((s.naturals 3*2)*2)+s.naturals 13)+1)+1)+1)))}

theorem cellLoad_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 41 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 12=cellLoadAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,cellLoadAfter]
  all_goals rfl

@[expose] def numericalSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 1200 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (s.naturals) 192 (s.naturals 5)) 193 (s.naturals 14)) 194 (s.naturals 15)) 195 (s.naturals 16)) 199 (s.naturals 7)) 200 (s.naturals 17)) 201 (s.naturals 18)) 202 (s.naturals 19)) 203 (s.naturals 20)) 204 (s.naturals 21)) 207 (s.naturals 22)) 32 (s.naturals 26)
    reals := Function.update (Function.update (Function.update (Function.update (s.reals) 160 (s.reals 5)) 161 (s.reals 10)) 162 (s.reals 11)) 163 (s.reals 12)
    memory := Function.update (Function.update (Function.update (Function.update (s.memory) (s.naturals 26) (s.reals 5)) (s.naturals 26) (s.reals 10)) (s.naturals 26) (s.reals 11)) (s.naturals 26) (s.reals 12)}

theorem numericalSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 53 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 21=numericalSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,numericalSetupAfter]
  all_goals rfl

@[expose] def identityFillSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 440 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 35 ((s.naturals 5*s.naturals 5))) 35 (((s.naturals 5*s.naturals 5)*2))) 36 (s.naturals 15)}

theorem identityFillSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 79 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 4=identityFillSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,identityFillSetupAfter]
  all_goals rfl

@[expose] def identityDiagonalSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 460 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 35 (s.naturals 5)) 36 (s.naturals 15)) 37 ((s.naturals 5+1))) 37 (((s.naturals 5+1)*2))}

theorem identityDiagonalSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 83 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 5=identityDiagonalSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,identityDiagonalSetupAfter]
  all_goals rfl

@[expose] def frameSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 330 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (s.naturals) 35 (s.naturals 5)) 36 (s.naturals 5)) 37 (s.naturals 15)) 38 (s.naturals 10)) 39 (s.naturals 5)) 40 (s.naturals 0)) 41 (0)) 42 (0)) 43 (s.naturals 3)) 44 (s.naturals 3)) 24 (1)}

theorem frameSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 11=frameSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,frameSetupAfter]
  all_goals rfl

@[expose] def cellCopySetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 330 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (s.naturals) 32 ((s.naturals 3*2))) 32 (((s.naturals 3*2)*2))) 37 ((s.naturals 13+((s.naturals 3*2)*2)))) 32 ((s.naturals 3+s.naturals 6))) 32 (((s.naturals 3+s.naturals 6)*2))) 32 ((((s.naturals 3+s.naturals 6)*2)*2))) 38 ((s.naturals 13+(((s.naturals 3+s.naturals 6)*2)*2)))) 35 (1)) 36 (2)) 39 (2)) 40 (2)) 41 (0)) 42 (0)) 43 (0)) 44 (0)) 24 (2)}

theorem cellCopySetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 110 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 16=cellCopySetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,cellCopySetupAfter]
  all_goals rfl

@[expose] def firstCutSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 140 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 36 (1)) 25 (1)) 38 (s.naturals 3)}

theorem firstCutSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 126 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=firstCutSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,firstCutSetupAfter]
  all_goals rfl

@[expose] def endpointSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 400 (by decide)
    naturals := Function.update (Function.update (s.naturals) 35 (s.naturals 22)) 37 (s.naturals 13)}

theorem endpointSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=endpointSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,endpointSetupAfter]
  all_goals rfl

@[expose] def secondCutSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 140 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 36 (0)) 25 (2)) 38 ((s.naturals 3+s.naturals 6))}

theorem secondCutSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 145 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=secondCutSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,secondCutSetupAfter]
  all_goals rfl

@[expose] def markerSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 430 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 35 (s.naturals 11)) 36 (s.naturals 3)) 37 (s.naturals 6)}

theorem markerSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 148 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=markerSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,markerSetupAfter]
  all_goals rfl

@[expose] def incrementCountAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 26 (by decide)
    naturals := Function.update (s.naturals) 8 ((s.naturals 8+1))}

theorem incrementCount_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 151 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 1=incrementCountAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,incrementCountAfter]
  all_goals rfl

@[expose] def guardYSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 700 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 35 ((s.naturals 0*s.naturals 0))) 35 (((s.naturals 0*s.naturals 0)*2))) 36 (s.naturals 10)) 32 (s.naturals 26)
    reals := Function.update (Function.update (s.reals) 16 (s.reals 14)) 17 (s.reals 10)
    memory := Function.update (Function.update (s.memory) (s.naturals 26) (s.reals 14)) (s.naturals 26) (s.reals 10)}

theorem guardYSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1100 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 9=guardYSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,guardYSetupAfter]
  all_goals rfl

@[expose] def multiplyQSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 800 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 32 (s.naturals 0)) 35 (s.naturals 54)) 36 (s.naturals 10)) 37 (s.naturals 55)}

theorem multiplyQSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1110 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 4=multiplyQSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,multiplyQSetupAfter]
  all_goals rfl

@[expose] def guardQSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 720 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 35 ((s.naturals 0*s.naturals 0))) 35 (((s.naturals 0*s.naturals 0)*2))) 36 (s.naturals 55)) 32 (s.naturals 26)
    reals := Function.update (Function.update (s.reals) 16 (s.reals 14)) 17 (s.reals 10)
    memory := Function.update (Function.update (s.memory) (s.naturals 26) (s.reals 14)) (s.naturals 26) (s.reals 10)}

theorem guardQSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1114 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 9=guardQSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,guardQSetupAfter]
  all_goals rfl

@[expose] def adjointSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 540 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 35 (s.naturals 0)) 36 (s.naturals 10)) 37 (s.naturals 56)}

theorem adjointSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1124 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=adjointSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,adjointSetupAfter]
  all_goals rfl

@[expose] def multiplyLeftSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 900 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 32 (s.naturals 0)) 35 (s.naturals 56)) 36 (s.naturals 9)) 37 (s.naturals 52)}

theorem multiplyLeftSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1127 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 4=multiplyLeftSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,multiplyLeftSetupAfter]
  all_goals rfl

@[expose] def guardLeftSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 740 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 35 ((s.naturals 0*s.naturals 0))) 35 (((s.naturals 0*s.naturals 0)*2))) 36 (s.naturals 52)) 32 (s.naturals 26)
    reals := Function.update (Function.update (s.reals) 16 (s.reals 14)) 17 (s.reals 10)
    memory := Function.update (Function.update (s.memory) (s.naturals 26) (s.reals 14)) (s.naturals 26) (s.reals 10)}

theorem guardLeftSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1131 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 9=guardLeftSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,guardLeftSetupAfter]
  all_goals rfl

@[expose] def multiplyRawSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 1000 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 32 (s.naturals 0)) 35 (s.naturals 52)) 36 (s.naturals 10)) 37 (s.naturals 53)}

theorem multiplyRawSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1141 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 4=multiplyRawSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,multiplyRawSetupAfter]
  all_goals rfl

@[expose] def guardRawSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 760 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (s.naturals) 35 ((s.naturals 0*s.naturals 0))) 35 (((s.naturals 0*s.naturals 0)*2))) 36 (s.naturals 53)) 32 (s.naturals 26)
    reals := Function.update (Function.update (s.reals) 16 (s.reals 14)) 17 (s.reals 10)
    memory := Function.update (Function.update (s.memory) (s.naturals 26) (s.reals 14)) (s.naturals 26) (s.reals 10)}

theorem guardRawSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1145 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 9=guardRawSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,guardRawSetupAfter]
  all_goals rfl

@[expose] def maskSetupAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 480 (by decide)
    naturals := Function.update (Function.update (Function.update (s.naturals) 32 (s.naturals 0)) 35 (s.naturals 53)) 36 (s.naturals 11)}

theorem maskSetup_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1155 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 3=maskSetupAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,maskSetupAfter]
  all_goals rfl

@[expose] def swapOutputsAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 1199 (by decide)
    naturals := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (s.naturals) 57 (s.naturals 9)) 9 (s.naturals 53)) 53 (s.naturals 9)) 57 (s.naturals 54)) 54 (s.naturals 55)) 55 (s.naturals 54)}

theorem swapOutputs_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1158 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 7=swapOutputsAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,swapOutputsAfter]
  all_goals rfl

@[expose] def exceptionFlagAfter (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    MachineState (levelProgram k) :=
  {s with
    pc := controlLabel k 1199 (by decide)
    naturals := Function.update (s.naturals) 23 (1)}

theorem exceptionFlag_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 1198 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s 1=exceptionFlagAfter k s := by
  apply MultiplyVM.state_ext
  all_goals simp [Function.update_apply,Fin.ext_iff,runFrom,transition,naturalOperation,hpc,hs,hz,h1,h2,exceptionFlagAfter]
  all_goals rfl

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
