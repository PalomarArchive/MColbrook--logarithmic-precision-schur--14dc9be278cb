module
public import Schur.BFSLevelTrace
public import Schur.MainAllPathsRepeatTrace
public import Schur.MainSweepNaturalResources
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_ready_level_trace {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (n D gridBits M : ℕ) (numeric : SweepNumerics p n)
    (resources : ∀j,SweepNaturalResources p (mainRepeatData n p.magnitude j) M)
    (snapshot : ∀j,(mainRepeatData n p.magnitude j).snapshot+2*(n+1)≤M)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualSubdivisionProgram M)
    (j : ℕ) (nodes : List BlockNode) (s : MachineState actualSubdivisionProgram)
    (ready : MainAllPathsRepeatState p n D gridBits M j nodes s)
    (T : ℕ)
    (returnPC:(runFrom actualLevelProgram A tape (repeatPreparedProjection s) T).pc=
      controlLabel actualLocalSplitKernel 1199 (by decide))
    (returnStatus:(runFrom actualLevelProgram A tape (repeatPreparedProjection s) T).status=.running):
    LevelTraceLedger A tape (repeatPreparedProjection s) p T := by
  let d:=mainRepeatData n p.magnitude j
  let v:=levelEntryAfter actualLocalSplitKernel s
  let u:=repeatPreparedProjection s
  have res:=resources j
  have vNative:=level_entry_natural_reset actualLocalSplitKernel s M res.suffix.two ready.naturals
  have native:∀r,u.naturals r≤M:=by
    intro r
    exact vNative ((repeatEmbedding actualLocalSplitKernel).naturals r)
  have storage:StorageInvariant u:=
    projectState_storageInvariant (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 v ready.storage
  have same (r:Fin 256) (ne:r≠22):u.naturals r=s.naturals r:=by
    change Function.update s.naturals 22 (s.naturals 58%2) ((repeatEmbedding actualLocalSplitKernel).naturals r)=_
    rw [repeat_level_natural_identity]
    simp only [Function.update_apply,if_neg ne]
  have used:u.naturals 7≤p.entryCap:=(same 7 (by decide)).trans_le ready.entries
  have count:u.naturals 8=nodes.length:=(same 8 (by decide)).trans ready.count
  have ledger:u.usedBits=2*p.wordWidth*(u.naturals 7)+gridBits:=by
    rw [same 7 (by decide)]
    exact ready.bits
  have frameRoom:d.frame+2*d.n*d.n≤M:=by
    have bound:=res.suffix.buffers .frame
    change d.frame+2*d.n*d.n+1≤M at bound
    omega
  have sourceLiteral:=subroutine_source_literal_bound (repeatEmbedding actualLocalSplitKernel)
    (controlLabel actualLocalSplitKernel 1199 (by decide)) 30 (level_code_1199 actualLocalSplitKernel)
    (fun _ h=>h) M literal
  exact all_paths_level_trace_at_return A tape u p d (levelHorizontal j) nodes gridBits M rfl
    ready.context ready.partition count used ledger storage native
    (main_sweep_static_layout n p.magnitude _ _) (main_sweep_initialization_layout n p.magnitude _ _)
    (main_sweep_suffix_layout n p.magnitude _ _) numeric res frameRoom (snapshot j) sourceLiteral room
    T returnPC returnStatus

end SchurFormal.MainVM
