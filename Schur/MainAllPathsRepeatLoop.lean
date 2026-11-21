module
public import Schur.MainAllPathsRepeatStep
public import Schur.BFSRepeatSafeEntryBounds
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_all_paths_repeat_loop {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (p : Controls) (n D gridBits M : ℕ) (numeric : SweepNumerics p n)
    (resources : ∀j,SweepNaturalResources p (mainRepeatData n p.magnitude j) M)
    (snapshot : ∀j,(mainRepeatData n p.magnitude j).snapshot+2*(n+1)≤M)
    (room : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualSubdivisionProgram M)
    (s : MachineState actualSubdivisionProgram)
    (hpc : s.pc=repeatLabel actualLocalSplitKernel 0 (by decide)) (hs : s.status=.running)
    (native : ∀r,s.naturals r≤M) (storage : StorageInvariant s)
    (ready : MainAllPathsRepeatReady p n D gridBits M (initializeAfter actualLocalSplitKernel s)) :
    ∃T≤D*(allPathsLevelBudget p n+7)+7,
      let out:=runFrom actualSubdivisionProgram A tape s T
      out.pc=repeatLabel actualLocalSplitKernel 19 (by decide) ∧ out.status=.running ∧
      I0Memory n p.b out.memory ∧ StorageInvariant out ∧
      (∀r,out.naturals r≤M) ∧
      (∀t,t≤T → ∀r,(runFrom actualSubdivisionProgram A tape s t).naturals r≤M^(2^128)) ∧
      (out.naturals 23=0 →
        UpperTriangular (MultiplyVM.memoryMatrix n (out.naturals 9) out.memory) ∧
        out.naturals 54+2*n*n≤BFSHeap.base n .output ∧
        out.naturals 9+2*n*n≤BFSHeap.base n .output) := by
  let Ready:=MainAllPathsRepeatReady p n D gridBits M
  have safety:∀q,Ready q → I0Memory n p.b q.memory:=by
    intro q hq
    obtain ⟨j,nodes,h⟩:=hq
    exact h.exceptional
  obtain ⟨T,hT,exit,reset,through,safe⟩:=repeat_entry_bounded_safe actualLocalSplitKernel A tape D
    (allPathsLevelBudget p n+5) M (resources 0).suffix.two literal (I0Memory n p.b) Ready
    (main_all_paths_repeat_control p n D gridBits M)
    (main_all_paths_repeat_naturals p n D gridBits M) safety
    (main_all_paths_repeat_step A tape p n D gridBits M numeric resources snapshot room literal)
    s hpc hs native ready
  have cost:T≤D*(allPathsLevelBudget p n+7)+7:=by
    calc
      T≤D*((allPathsLevelBudget p n+5)+2)+7:=hT
      _=_:=by ring
  refine ⟨T,cost,exit.pc,exit.status,safe,runFrom_storageInvariant _ A tape s storage T,reset,through,?_⟩
  intro normal
  obtain ⟨q,hq,scalar,origin⟩:=exit.origin normal
  have sourceOrigin : runFrom actualSubdivisionProgram A tape s T=
      {q with pc:=repeatLabel actualLocalSplitKernel 19 (by decide)}:=origin
  rw [sourceOrigin]
  obtain ⟨troom,qroom⟩:=main_all_paths_repeat_output_room p n D gridBits M q hq
  exact ⟨main_all_paths_repeat_scalar_terminal p n D gridBits M q hq scalar,qroom,troom⟩

end SchurFormal.MainVM
