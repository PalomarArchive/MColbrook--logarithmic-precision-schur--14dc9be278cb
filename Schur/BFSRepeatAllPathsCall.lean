module
public import Schur.BFSAllPathsLevel
public import Schur.BFSSourceRepeatCycle
public import Schur.BFSRepeatControlBounds
public import Schur.SubroutineLiteralBounds
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem repeat_all_paths_level_call {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualSubdivisionProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (old : List BlockNode) (gridBits M : ℕ)
    (hpc : s.pc=(repeatEmbedding actualLocalSplitKernel).labels 0)
    (ctx : SweepContext actualLocalSplitKernel
      (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) p d horizontal)
    (partition : MarkerPartition s.memory d.n d.markers old)
    (count : s.naturals 8=old.length) (used : s.naturals 7≤p.entryCap)
    (ledger : s.usedBits=2*p.wordWidth*(s.naturals 7)+gridBits)
    (storage : StorageInvariant s) (native : ∀r,s.naturals r≤M)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (suffixLayout : SuffixLayout d.toSuffixData)
    (markerOutside : ∀i,i≤d.n → SuffixOutside d.toSuffixData (d.markers+i))
    (numeric : SweepNumerics p d.n) (res : SweepNaturalResources p d M)
    (frameRoom : d.frame+2*d.n*d.n≤M) (snapshotRoom : d.snapshot+2*(d.n+1)≤M)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualSubdivisionProgram M) :
    ∃T≤allPathsLevelBudget p d.n+1,
      let q:=runFrom actualSubdivisionProgram A tape s T
      q.pc=repeatLabel actualLocalSplitKernel 10 (by decide) ∧ q.status=.running ∧
      AllPathsLevelReturn (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
        (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding
          (controlLabel actualLocalSplitKernel 1199 (by decide)) q) p d horizontal gridBits ∧
      (∀r,q.naturals r≤M) ∧
      ∀t,t≤T → ∀r,(runFrom actualSubdivisionProgram A tape s t).naturals r≤M^(2^128) := by
  let e:=repeatEmbedding actualLocalSplitKernel
  let u : MachineState actualLevelProgram:=projectState e.toRegisterEmbedding 0 s
  have sourceLiteral:=subroutine_source_literal_bound e (controlLabel actualLocalSplitKernel 1199 (by decide))
    30 (level_code_1199 actualLocalSplitKernel) (fun _ h=>h) M literal
  obtain ⟨T,hT,returned,reset,through⟩:=all_paths_level_bounded A tape u p d horizontal old gridBits M
    rfl ctx partition count used ledger (projectState_storageInvariant e.toRegisterEmbedding 0 s storage)
    (fun r=>native (e.naturals r)) layout initLayout suffixLayout markerOutside numeric res frameRoom snapshotRoom room sourceLiteral
  let src : MachineState actualLevelProgram:=runFrom actualLevelProgram A tape u T
  let dst : MachineState actualSubdivisionProgram:=runFrom actualSubdivisionProgram A tape s T
  have hf:=kernel_subroutine_call e (controlLabel actualLocalSplitKernel 1199 (by decide)) 30
    (level_code_1199 actualLocalSplitKernel) (fun _ h=>h) A tape s T hpc ⟨returned.pc,returned.status⟩
  have dstPC:dst.pc=repeatLabel actualLocalSplitKernel 1219 (by decide):=hf.1
  have dstStatus:dst.status=.running:=hf.2.1
  let q : MachineState actualSubdivisionProgram:={dst with pc:=repeatLabel actualLocalSplitKernel 10 (by decide)}
  have jump:runFrom actualSubdivisionProgram A tape dst 1=q:=repeat_patched_return_steps A tape dst dstPC dstStatus
  have view : projectState e.toRegisterEmbedding (controlLabel actualLocalSplitKernel 1199 (by decide)) q=src := by
    apply MultiplyVM.state_ext
    · exact returned.pc.symm
    · funext r;exact hf.2.2.2.2.2.1 r
    · funext r;exact hf.2.2.2.2.2.2.1 r
    · exact hf.2.2.1
    · exact hf.2.2.2.1
    · exact hf.2.2.2.2.1
    · exact dstStatus.trans returned.status.symm
  have dstNative : ∀r,dst.naturals r≤M := by
    intro r
    have eq:(e.naturals r)=r:=repeat_level_natural_identity r
    have h : dst.naturals (e.naturals r)=src.naturals r:=hf.2.2.2.2.2.2.1 r
    rw [eq] at h
    exact h.le.trans (reset r)
  have avoids:=runFrom_prefix_avoids_halt A tape u T returned.status
    (controlLabel actualLocalSplitKernel 1199 (by decide)) 30 (level_code_1199 actualLocalSplitKernel)
  have startRelation:StateRelation e.toRegisterEmbedding u s:=projectState_relation _ 0 s hpc
  have childPrefix : ∀c,c≤T → ∀r,(runFrom actualSubdivisionProgram A tape s c).naturals r≤M^(2^128) := by
    intro c hc r
    have sim:=runFrom_subroutine e A tape u s startRelation c (fun i hi _=>avoids i (by omega))
    have eq:e.naturals r=r:=repeat_level_natural_identity r
    have hn:(runFrom actualSubdivisionProgram A tape s c).naturals (e.naturals r)=
        (runFrom actualLevelProgram A tape u c).naturals r:=sim.2.2.1 r
    rw [eq] at hn
    exact hn.le.trans (through c hc r)
  have finalPrefix:=repeat_short_natural_prefix actualLocalSplitKernel A tape dst M res.suffix.two literal dstNative 1 (by decide)
  have allPrefix:=prefix_naturals_append A tape s dst T 1 (M^(2^128)) rfl childPrefix finalPrefix
  refine ⟨T+1,by omega,?_,?_,?_,?_,allPrefix⟩
  · rw [runFrom_add,jump]
  · rw [runFrom_add,jump]
    exact dstStatus
  · rw [runFrom_add,jump,view]
    exact returned
  · rw [runFrom_add,jump]
    exact dstNative

end SchurFormal.BFSRepeatVM
