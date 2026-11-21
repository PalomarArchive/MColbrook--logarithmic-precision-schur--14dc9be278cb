module
public import Schur.MainProgram
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
theorem main_fallback_code (pc:Fin (mainShape.extraLabels+1)) (hpc:pc.val<1024):
    mainProgram.code pc=mainFallback pc:=by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback
  intro block hb a he
  simp only [mainBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have hv:=congrArg Fin.val he
    change familyLabelStart mainSources _+a.val=pc.val at hv
    unfold familyLabelStart at hv
    omega

end SchurFormal.MainVM
