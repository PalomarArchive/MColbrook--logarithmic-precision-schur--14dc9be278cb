module
public import Schur.BFSSourceStateRetarget
public import Schur.BFSRepeatPhases
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

@[expose] def repeatPreparedProjection (s : MachineState actualSubdivisionProgram) :
    MachineState actualLevelProgram :=
  projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
    (levelEntryAfter actualLocalSplitKernel s)

theorem levelHorizontal_word (j : ℕ) :
    (if levelHorizontal j then 1 else 0 : ℕ)=j%2 := by
  have lt:=Nat.mod_lt j (show 0<2 by decide)
  by_cases odd:j%2=1
  · simp [levelHorizontal,odd]
  · have even:j%2=0:=by omega
    simp [levelHorizontal,even]

theorem repeat_level_natural_identity
    (r : Fin (actualLevelProgram.extraNaturals+3)) :
    (repeatEmbedding actualLocalSplitKernel).naturals r=r := by
  apply Fin.ext
  change 0+r.val=r.val
  omega

theorem repeat_continue_retarget
    (s : MachineState actualSubdivisionProgram) (p : Controls) (d : SweepData)
    (oldHorizontal : Bool) (value : State d.n) (j : ℕ)
    (rep : SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
      p d oldHorizontal value)
    (level : s.naturals 58=j) (storage : StorageInvariant s) :
    SourceLevelState (repeatPreparedProjection (continueAfter actualLocalSplitKernel s))
      p d (levelHorizontal (j+1)) value := by
  let source:=projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s
  let target:=repeatPreparedProjection (continueAfter actualLocalSplitKernel s)
  have st : StorageInvariant target := by
    apply projectState_storageInvariant
    exact storage
  apply SourceLevelState.retarget source target p d oldHorizontal (levelHorizontal (j+1)) value rep
    rep.context.status rfl rfl rfl ?_ (fun _=>rfl) ?_ st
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
