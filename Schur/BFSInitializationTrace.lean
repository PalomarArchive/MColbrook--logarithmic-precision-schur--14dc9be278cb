module
public import Schur.BFSLevelInitialization
public import Schur.BFSDescriptorTrace
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local notation "k"=>actualLocalSplitKernel

theorem level_initialization_trace {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState (levelProgram k)) (n wordBits:ℕ)
    (hpc:s.pc=controlLabel k 0 (by decide)) (hs:s.status=.running) (hn:s.naturals 0=n):
    traceSum levelDescriptorCharge A tape s (8*n*n+24*n+63)=0 ∧
    traceAll (levelDescriptorFits wordBits cap) A tape s (8*n*n+24*n+63):=by
  let first:=entrySetupAfter k s
  let T:=8*n*n+24*n+50
  let e:=initializationEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 first
  let middle:=runFrom (levelProgram k) A tape first T
  have entry:=entry_setup_steps k A tape s hpc hs
  have sn:src.naturals 0=n:=by
    change first.naturals 64=n
    simpa [first,entrySetupAfter,Function.update_apply,Fin.ext_iff] using hn
  have sf:src.naturals 4=s.naturals 10:=by
    change first.naturals 68=s.naturals 10
    simp [first,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have sm:src.naturals 5=s.naturals 11:=by
    change first.naturals 69=s.naturals 11
    simp [first,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have st:src.naturals 6=s.naturals 12:=by
    change first.naturals 70=s.naturals 12
    simp [first,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have sourceRun:=BFSInitializationVM.initialization_entry_return A tape src n
    (s.naturals 10) (s.naturals 11) (s.naturals 12) rfl hs sn sf sm st
  have relation:=projectState_relation e.toRegisterEmbedding 0 first (show first.pc=e.labels 0 from rfl)
  have avoids:=runFrom_prefix_avoids_halt A tape src T sourceRun.2.1 90 0 rfl
  have lifted:=runFrom_subroutine e A tape src first relation T (fun i hi _=>avoids i hi)
  have midPC:middle.pc=controlLabel k 290 (by decide):=by
    have pc:=lifted.1
    rw [sourceRun.1] at pc
    exact pc
  have midStatus:middle.status=.running:=lifted.2.2.2.2.2.2.trans sourceRun.2.1
  have initialAvoid:traceAll (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape s 11:=by
    intro i hi
    interval_cases i <;> simp [runFrom,transition,hpc,hs] <;> decide
  have childAvoid:traceAll (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape first T:=by
    intro i hi
    have rel:=runFrom_subroutine e A tape src first relation i (fun j hj _=>avoids j (by omega))
    rw [rel.1]
    intro equal
    have value:=congrArg Fin.val equal
    change 200+(runFrom BFSInitializationVM.initializationProgram A tape src i).pc.val=4419 at value
    have bound:(runFrom BFSInitializationVM.initializationProgram A tape src i).pc.val<91:=
      (runFrom BFSInitializationVM.initializationProgram A tape src i).pc.isLt
    omega
  have finalAvoid:traceAll (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape middle 2:=by
    intro i hi
    interval_cases i <;> simp [runFrom,transition,midPC,midStatus] <;> decide
  have laterAvoid:=traceAll_add (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape first T 2 childAvoid finalAvoid
  have allAvoid:=traceAll_add (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape s 11 (T+2) initialAvoid
    (by rw [entry];exact laterAvoid)
  have none:∀i,i<8*n*n+24*n+63 → (runFrom (levelProgram k) A tape s i).pc≠4419:=by
    intro i hi
    exact allAvoid i (by dsimp only [T];omega)
  exact ⟨traceSum_zero_of_no_hook 4419 192 196 A tape s _ none,
    traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s _ none⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
