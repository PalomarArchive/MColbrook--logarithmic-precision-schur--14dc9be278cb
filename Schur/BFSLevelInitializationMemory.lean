module
public import Schur.BFSActualPrograms
public import Schur.BFSLevelInitialization
public import Schur.BFSSweepInitializationMemory
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational BFSPhysical SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem level_initialized_memory {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (d : SweepData)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 0 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=d.n) (hf : s.naturals 10=d.frame)
    (hm : s.naturals 11=d.markers) (ht : s.naturals 12=d.snapshot)
    (layout : SweepInitializationLayout d) :
    (runFrom actualLevelProgram A tape s (8*d.n*d.n+24*d.n+63)).memory=
      initializedSweepMemory d (Function.update s.memory (s.naturals 26) (s.reals 8)) (s.reals 8) := by
  let e := initializationEmbedding actualLocalSplitKernel
  let first := entrySetupAfter actualLocalSplitKernel s
  let src := projectState e.toRegisterEmbedding 0 first
  have sn : src.naturals 0=d.n := by
    change first.naturals 64=d.n
    simpa [first,entrySetupAfter,Function.update_apply,Fin.ext_iff] using hn
  have sf : src.naturals 4=d.frame := by
    change first.naturals 68=d.frame
    simpa [first,entrySetupAfter,Function.update_apply,Fin.ext_iff] using hf
  have sm : src.naturals 5=d.markers := by
    change first.naturals 69=d.markers
    simpa [first,entrySetupAfter,Function.update_apply,Fin.ext_iff] using hm
  have st : src.naturals 6=d.snapshot := by
    change first.naturals 70=d.snapshot
    simpa [first,entrySetupAfter,Function.update_apply,Fin.ext_iff] using ht
  have memory := BFSInitializationVM.initialization_entry_memory A tape src d.n d.frame d.markers d.snapshot
    rfl hs sn sf sm st layout.separated
  have result := level_initialized_return actualLocalSplitKernel A tape s d.n hpc hs hn
  have equality := result.2.2.2.2.1
  change (runFrom actualLevelProgram A tape s (8*d.n*d.n+24*d.n+63)).memory=
    (runFrom BFSInitializationVM.initializationProgram A tape src (8*d.n*d.n+24*d.n+50)).memory at equality
  rw [equality,memory]
  have sourceZero : src.reals 0=s.reals 8 := by
    change first.reals 16=s.reals 8
    simp [first,entrySetupAfter,Function.update_apply]
  rw [sourceZero]
  rfl

end SchurFormal.BFSLevelVM
