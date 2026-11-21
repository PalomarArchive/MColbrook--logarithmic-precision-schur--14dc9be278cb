module
public import Schur.BFSLevelInitializationFrame
public import Schur.BFSInitializationBounds
public import Schur.SubroutineReturnBounds
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_initialization_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (n M : ℕ)
    (hpc : s.pc=controlLabel k 0 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hframe : s.naturals 10+2*n*n≤M) (hsnapshot : s.naturals 12+2*(n+1)≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s (8*n*n+24*n+63)).naturals r≤M) ∧
    ∀t,t≤8*n*n+24*n+63 → ∀r,
      (runFrom (levelProgram k) A tape s t).naturals r≤M^(2^128) := by
  let first:=entrySetupAfter k s
  let e:=initializationEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 first
  let T:=8*n*n+24*n+50
  let middle:=runFrom (levelProgram k) A tape first T
  have entry:=entry_setup_steps k A tape s hpc hs
  have firstNat:∀r,first.naturals r≤M:=by
    intro r
    simp only [first,entrySetupAfter,Function.update_apply]
    split_ifs <;> first | omega | exact hNat _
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
  have sourceLiteral:NativeLiteralBound BFSInitializationVM.initializationProgram M:=by
    intro pc out value next code
    have linked:=e.code pc (by intro hp;subst pc;cases code)
    rw [code] at linked
    exact literal (e.labels pc) (e.naturals out) value (e.labels next) linked
  have caps:=BFSInitializationVM.initialization_entry_natural_bounds A tape src n
    (s.naturals 10) (s.naturals 11) (s.naturals 12) M rfl hs sn sf sm st hM
    (fun r=>firstNat (e.naturals r)) hframe hsnapshot sourceLiteral
  have sourceRun:=BFSInitializationVM.initialization_entry_return A tape src n
    (s.naturals 10) (s.naturals 11) (s.naturals 12) rfl hs sn sf sm st
  have middleNat:∀r,middle.naturals r≤M:=
    subroutine_return_naturals_bound e 90 0 rfl (fun _ hp=>hp) A tape first T M
      rfl sourceRun.2.1 firstNat caps.1
  have childThrough:=subroutine_prefix_naturals_bound e 90 0 rfl (fun _ hp=>hp)
    A tape first T (M^(2^20)) rfl sourceRun.2.1
    (fun r=>(firstNat r).trans (Nat.le_self_pow (by decide) M)) caps.2
  obtain ⟨relation,_,_⟩:=level_initialization_call k A tape first n (s.naturals 10)
    (s.naturals 11) (s.naturals 12) rfl hs sn sf sm st
  have midPC:middle.pc=controlLabel k 290 (by decide):=by
    have pc:=relation.1
    rw [sourceRun.1] at pc
    exact pc
  have midStatus:middle.status=.running:=relation.2.2.2.2.2.2.trans sourceRun.2.1
  let out:MachineState (levelProgram k):=
    {middle with pc:=controlLabel k 12 (by decide),naturals:=Function.update middle.naturals 3 0}
  have finish:runFrom (levelProgram k) A tape middle 2=out:=by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,midPC,midStatus,out]
  have execution:runFrom (levelProgram k) A tape s (8*n*n+24*n+63)=out:=by
    rw [show 8*n*n+24*n+63=11+(T+2) by dsimp [T];omega,
      runFrom_add,entry,runFrom_add,finish]
  constructor
  · rw [execution]
    intro r
    simp only [out,Function.update_apply]
    split_ifs <;> first | omega | exact middleNat _
  · have firstThrough:=runFrom_prefix_naturals_bound A tape s M 128 hM literal hNat
    have lastThrough:=runFrom_prefix_naturals_bound A tape middle M 128 hM literal middleNat
    have later:=prefix_naturals_append A tape first middle T 2 (M^(2^128)) rfl
      (fun t ht r=>(childThrough t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (fun t ht r=>lastThrough t (by omega) r)
    have whole:=prefix_naturals_append A tape s first 11 (T+2) (M^(2^128)) entry
      (fun t ht r=>firstThrough t (by omega) r) later
    simpa only [T,show 11+(8*n*n+24*n+50+2)=8*n*n+24*n+63 by omega] using whole

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
