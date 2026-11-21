module
public import Schur.DescriptorNoHook
public import Schur.BFSDescriptorTrace
public import Schur.BFSLevelIdentityCalls
public import Schur.BFSLevelCopyReturn
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_copy_no_hook (k:LocalSplitKernel) (hook:Fin ((levelProgram k).extraLabels+1))
    (hookBound:1200≤hook.val) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState (levelProgram k)) (c:CopyVM.Config)
    (hpc:s.pc=(copyEmbedding k).labels 0)
    (inputs:CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 s) c):
    ∀i,i<(20*c.cols+4)*c.rows+6→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
  let e:=copyEmbedding k
  let u:=projectState e.toRegisterEmbedding 0 s
  have pref:=CopyVM.copy_prefix_avoids_return A tape u c inputs rfl
  apply subroutine_noHook_through_return e A tape u s (projectState_relation _ 0 s hpc) hook
    ((20*c.cols+4)*c.rows+5)
  · intro pc heq
    have hv:=congrArg Fin.val heq
    change 330+pc.val=hook.val at hv
    have hp:pc.val<41:=pc.isLt
    omega
  · intro i hi _;exact pref i hi

#print axioms level_copy_no_hook
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
