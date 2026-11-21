module
public import Schur.BFSStructuralCallTrace
public import Schur.BFSLevelCellCalls
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_endpoint_no_descriptor {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (base leader : ℕ) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 400 (by decide))
    (hs : s.status=.running)
    (hh : s.naturals 35=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0)
    (hb : s.naturals 37=base) (hn : s.naturals 38=leader) :
    ∀i, i<11 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let e:=endpointEmbedding k
  let u:=projectState e.toRegisterEmbedding 0 s
  have hPrefix:=CellEndpointVM.endpoint_prefix_avoids_return A tape u base leader horizontal lower
    rfl hs hh hl hb hn
  apply subroutine_noHook_through_return e A tape u s (projectState_relation _ 0 s hpc) hook 10
  · intro pc equal
    have value:=congrArg Fin.val equal
    change 400+pc.val=hook.val at value
    have bound : pc.val<16:=pc.isLt
    omega
  · intro i hi _
    exact hPrefix i hi

theorem level_marker_no_descriptor {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (base start rank : ℕ)
    (hpc : s.pc=controlLabel k 430 (by decide))
    (hs : s.status=.running)
    (hb : s.naturals 35=base) (hstart : s.naturals 36=start) (hr : s.naturals 37=rank) :
    ∀i, i<4 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let e:=markerEmbedding k
  let u:=projectState e.toRegisterEmbedding 0 s
  have hPrefix:=MarkerStoreVM.marker_prefix_avoids_return A tape u base start rank
    rfl hs hb hstart hr
  apply subroutine_noHook_through_return e A tape u s (projectState_relation _ 0 s hpc) hook 3
  · intro pc equal
    have value:=congrArg Fin.val equal
    change 430+pc.val=hook.val at value
    have bound : pc.val<4:=pc.isLt
    omega
  · intro i hi _
    exact hPrefix i hi

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
