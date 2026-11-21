module
public import Schur.MainAllPathsRepeatState
public import Schur.BFSRepeatSweepContinue
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_all_paths_repeat_safe (p : Controls) (n D gridBits M j : ℕ)
    (nodes : List BlockNode) (s q : MachineState actualSubdivisionProgram)
    (h : MainAllPathsRepeatState p n D gridBits M j nodes s)
    (ret : AllPathsLevelReturn (repeatPreparedProjection s)
      (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding
        (controlLabel actualLocalSplitKernel 1199 (by decide)) q)
      p (mainRepeatData n p.magnitude j) (levelHorizontal j) gridBits) :
    I0Memory n p.b q.memory := by
  intro a ha
  exact (ret.below a (main_repeat_protected_exceptional n p.magnitude j a ha)).trans (h.exceptional a ha)

theorem main_all_paths_repeat_next (p : Controls) (n D gridBits M j : ℕ)
    (nodes : List BlockNode) (s q : MachineState actualSubdivisionProgram)
    (h : MainAllPathsRepeatState p n D gridBits M j nodes s)
    (ret : AllPathsLevelReturn (repeatPreparedProjection s)
      (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding
        (controlLabel actualLocalSplitKernel 1199 (by decide)) q)
      p (mainRepeatData n p.magnitude j) (levelHorizontal j) gridBits)
    (native : ∀r,q.naturals r≤M) (storage : StorageInvariant q)
    (before : j<D) (normal : q.naturals 23=0) :
    MainAllPathsRepeatReady p n D gridBits M (continueAfter actualLocalSplitKernel q) := by
  let d:=mainRepeatData n p.magnitude j
  let projected:=projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding
    (controlLabel actualLocalSplitKernel 1199 (by decide)) q
  obtain ⟨children,ctx,partition,count,used,bits,terminal⟩:=ret.normal normal
  have qlevel:q.naturals 58=j:=ret.counters.1.trans h.level
  have qdepth:q.naturals 59=D:=ret.counters.2.trans h.depth
  have ctx0 : SweepContext actualLocalSplitKernel
      (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 q)
      p d.swapOutputs (levelHorizontal j) :=
    SweepContext.retarget_horizontal projected _ p d.swapOutputs (levelHorizontal j) (levelHorizontal j)
      ctx ctx.status rfl (fun _ _ _=>rfl) (fun _=>rfl) ctx.horizontal
  have changed:=repeat_continue_sweep_context q p d.swapOutputs (levelHorizontal j) j ctx0 qlevel
  have context : SweepContext actualLocalSplitKernel
      (repeatPreparedProjection (continueAfter actualLocalSplitKernel q))
      p (mainRepeatData n p.magnitude (j+1)) (levelHorizontal (j+1)) := by
    dsimp only [d,mainRepeatData] at changed ⊢
    cases odd:levelHorizontal j
    · rw [levelHorizontal_successor,odd] at changed ⊢
      exact changed
    · rw [levelHorizontal_successor,odd] at changed ⊢
      exact changed
  have nativeReset:=continue_natural_reset actualLocalSplitKernel q M D native
    (by rw [qlevel];exact before) (by rw [←h.depth];exact h.naturals 59)
  refine ⟨j+1,children,?_,by omega,?_,?_,context,partition,count,used,bits,storage,terminal,
    main_all_paths_repeat_safe p n D gridBits M j nodes s q h ret,nativeReset⟩
  · rfl
  · change q.naturals 58+1=j+1
    rw [qlevel]
  · exact qdepth

end SchurFormal.MainVM
