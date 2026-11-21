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

theorem level_copy_no_descriptor {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (c:CopyVM.Config)
    (hpc:s.pc=(copyEmbedding actualLocalSplitKernel).labels 0)
    (inputs:CopyVM.Inputs (projectState (copyEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) c):
    ∀i,i<(20*c.cols+4)*c.rows+6→(runFrom actualLevelProgram A tape s i).pc≠4419:=by
  let e:=copyEmbedding actualLocalSplitKernel
  let u:=projectState e.toRegisterEmbedding 0 s
  have pref:=CopyVM.copy_prefix_avoids_return A tape u c inputs rfl
  apply subroutine_noHook_through_return e A tape u s (projectState_relation _ 0 s hpc) 4419
    ((20*c.cols+4)*c.rows+5)
  · intro pc heq
    have hv:=congrArg Fin.val heq
    change 330+pc.val=4419 at hv
    have hp:pc.val<41:=pc.isLt
    omega
  · intro i hi _;exact pref i hi

theorem level_identity_fill_no_descriptor {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (count base:ℕ)
    (hpc:s.pc=controlLabel actualLocalSplitKernel 440 (by decide)) (hs:s.status=.running)
    (hc:s.naturals 35=count) (hb:s.naturals 36=base):
    ∀i,i<4*count+4→(runFrom actualLevelProgram A tape s i).pc≠4419:=by
  let e:=identityFillEmbedding actualLocalSplitKernel
  let u:=projectState e.toRegisterEmbedding 0 s
  have pref:=FillVM.fill_prefix_avoids_return A tape u count base rfl hs hc hb
  apply subroutine_noHook_through_return e A tape u s (projectState_relation _ 0 s hpc) 4419 (4*count+3)
  · intro pc heq
    have hv:=congrArg Fin.val heq
    change 440+pc.val=4419 at hv
    have hp:pc.val<11:=pc.isLt
    omega
  · intro i hi _;exact pref i hi

theorem level_identity_diagonal_no_descriptor {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (count base stride:ℕ)
    (hpc:s.pc=controlLabel actualLocalSplitKernel 460 (by decide)) (hs:s.status=.running)
    (hc:s.naturals 35=count) (hb:s.naturals 36=base) (hst:s.naturals 37=stride):
    ∀i,i<5*count+4→(runFrom actualLevelProgram A tape s i).pc≠4419:=by
  let e:=identityDiagonalEmbedding actualLocalSplitKernel
  let u:=projectState e.toRegisterEmbedding 0 s
  have pref:=StridedFillVM.fill_prefix_avoids_return A tape u count base stride rfl hs hc hb hst
  apply subroutine_noHook_through_return e A tape u s (projectState_relation _ 0 s hpc) 4419 (5*count+3)
  · intro pc heq
    have hv:=congrArg Fin.val heq
    change 460+pc.val=4419 at hv
    have hp:pc.val<11:=pc.isLt
    omega
  · intro i hi _;exact pref i hi

#print axioms level_copy_no_descriptor
#print axioms level_identity_fill_no_descriptor
#print axioms level_identity_diagonal_no_descriptor
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
