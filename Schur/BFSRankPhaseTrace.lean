module
public import Schur.BFSRankShortTrace
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem endpoint_phase_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<14 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let first:=endpointSetupAfter k s
  have setup:=endpointSetup_steps k A tape s hpc hs hz h1 h2
  have horizontalEq : first.naturals 35=if horizontal then 1 else 0 := by
    simpa [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff] using hh
  have lowerEq : first.naturals 36=if lower then 1 else 0 := by
    simpa [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff] using hl
  have call:=level_endpoint_no_descriptor k hook hookBound A tape first
    (s.naturals 13) (s.naturals 38) horizontal lower rfl hs horizontalEq lowerEq
    (by simp [first,endpointSetupAfter])
    (by simp [first,endpointSetupAfter,Fin.ext_iff])
  apply noHook_append A tape s hook 3 11
    (endpoint_setup_no_hook k hook hookBound A tape s hpc hs hz h1 h2)
  rw [setup]
  exact call

theorem marker_phase_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 148 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<7 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let first:=markerSetupAfter k s
  have setup:=markerSetup_steps k A tape s hpc hs hz h1 h2
  have call:=level_marker_no_descriptor k hook hookBound A tape first
    (s.naturals 11) (s.naturals 3) (s.naturals 6) rfl hs
    (by simp [first,markerSetupAfter,Fin.ext_iff])
    (by simp [first,markerSetupAfter,Fin.ext_iff])
    (by simp [first,markerSetupAfter])
  apply noHook_append A tape s hook 3 4
    (marker_setup_no_hook k hook hookBound A tape s hpc hs hz h1 h2)
  rw [setup]
  exact call

theorem cells_to_first_cut_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 110 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<68 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let c:=CellStorage.cellCopyConfig (s.naturals 13) (s.naturals 3)
    (s.naturals 3+s.naturals 6)
  let first:=cellCopySetupAfter k s
  let middle:=runFrom (levelProgram k) A tape first 50
  have setup:=cellCopySetup_steps k A tape s hpc hs hz h1 h2
  have copySafe:=level_copy_no_hook k hook hookBound A tape first c rfl
    (cellCopySetup_copy_inputs k s hs)
  change ∀i, i<50 → (runFrom (levelProgram k) A tape first i).pc≠hook at copySafe
  obtain ⟨pc,status,_,_,_,nat,_⟩:=level_copy_return_data k A tape first c rfl
    (cellCopySetup_copy_inputs k s hs)
  change middle.pc=controlLabel k 190 (by decide) at pc
  change middle.status=.running at status
  change ∀r : Fin ((levelProgram k).extraNaturals+3), r.val<32 ∨ 52 ≤ r.val →
    middle.naturals r=first.naturals r at nat
  have zero : middle.naturals 30=0 := by
    rw [nat 30 (Or.inl (by change 30<32;decide))]
    simpa [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff] using hz
  have one : middle.naturals 31=1 := by
    rw [nat 31 (Or.inl (by change 31<32;decide))]
    simpa [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff] using h1
  have two : middle.naturals 29=2 := by
    rw [nat 29 (Or.inl (by change 29<32;decide))]
    simpa [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff] using h2
  have afterCopy:=noHook_append A tape first hook 50 2 copySafe
    (copy_dispatch_no_hook k hook hookBound A tape middle pc status zero one two)
  apply noHook_append A tape s hook 16 52
    (cell_copy_setup_no_hook k hook hookBound A tape s hpc hs hz h1 h2)
  rw [setup]
  exact afterCopy

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
