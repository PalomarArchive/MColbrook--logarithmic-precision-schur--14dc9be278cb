module
public import Schur.BFSRepeatSweepContext
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem repeat_continue_sweep_context
    (s : MachineState actualSubdivisionProgram) (p : Controls) (d : SweepData)
    (oldHorizontal : Bool) (j : ℕ)
    (ctx : SweepContext actualLocalSplitKernel
      (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) p d oldHorizontal)
    (level : s.naturals 58=j) :
    SweepContext actualLocalSplitKernel
      (repeatPreparedProjection (continueAfter actualLocalSplitKernel s))
      p d (levelHorizontal (j+1)) := by
  let source:=projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s
  let target:=repeatPreparedProjection (continueAfter actualLocalSplitKernel s)
  apply SweepContext.retarget_horizontal source target p d oldHorizontal (levelHorizontal (j+1)) ctx
    ctx.status rfl ?_ (fun _=>rfl) ?_
  · intro r hr22 hr58
    have h22 : (repeatEmbedding actualLocalSplitKernel).naturals r≠22 := by
      intro eq
      apply hr22
      apply Fin.ext
      have hv:=congrArg Fin.val eq
      change 0+r.val=22 at hv
      change r.val=22
      omega
    have h58 : (repeatEmbedding actualLocalSplitKernel).naturals r≠58 := by
      intro eq
      apply hr58
      apply Fin.ext
      have hv:=congrArg Fin.val eq
      change 0+r.val=58 at hv
      change r.val=58
      omega
    change (Function.update (Function.update s.naturals 58 (s.naturals 58+1)) 22
      ((s.naturals 58+1)%2)) ((repeatEmbedding actualLocalSplitKernel).naturals r)=
      s.naturals ((repeatEmbedding actualLocalSplitKernel).naturals r)
    simp only [Function.update_apply,ite_eq_right h22,ite_eq_right h58]
  · change (Function.update (Function.update s.naturals 58 (s.naturals 58+1)) 22
      ((s.naturals 58+1)%2)) ((repeatEmbedding actualLocalSplitKernel).naturals 22)=_
    rw [repeat_level_natural_identity]
    simp only [Function.update_apply,ite_true,levelHorizontal_word,level]

end SchurFormal.BFSRepeatVM
