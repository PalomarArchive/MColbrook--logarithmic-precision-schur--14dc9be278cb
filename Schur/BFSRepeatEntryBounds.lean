module
public import Schur.BFSRepeatBounds
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem repeat_entry_bounded {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (D levelBudget M : ℕ) (hM : 2≤M)
    (literal : NativeLiteralBound (repeatProgram k) M)
    (Ready : MachineState (repeatProgram k) → Prop)
    (control : ∀s,Ready s → RepeatLoopControl k s D)
    (naturals : ∀s,Ready s → ∀r,s.naturals r≤M)
    (level : ∀s,Ready s → s.naturals 8≠s.naturals 0 → s.naturals 58<D →
      ∃steps≤levelBudget,
        let q:=runFrom (repeatProgram k) A tape s steps
        RepeatLevelControl k s q ∧ (q.naturals 23=0 → Ready (continueAfter k q)) ∧
          (∀r,q.naturals r≤M) ∧
          ∀t,t≤steps → ∀r,(runFrom (repeatProgram k) A tape s t).naturals r≤M^(2^128))
    (s : MachineState (repeatProgram k))
    (hpc : s.pc=repeatLabel k 0 (by decide)) (hs : s.status=.running)
    (hn : ∀r,s.naturals r≤M) (ready : Ready (initializeAfter k s)) :
    ∃steps≤D*(levelBudget+2)+7,
      let out:=runFrom (repeatProgram k) A tape s steps
      RepeatExitWithOrigin k Ready out ∧ (∀r,out.naturals r≤M) ∧
        ∀t,t≤steps → ∀r,(runFrom (repeatProgram k) A tape s t).naturals r≤M^(2^128) := by
  let v:=initializeAfter k s
  have init:=initialize_steps k A tape s hpc hs
  have initialPrefix:=repeat_short_natural_prefix k A tape s M hM literal hn 4 (by decide)
  obtain ⟨steps,hsteps,exit,normal,through⟩:=repeat_loop_bounded k A tape D levelBudget M hM literal
    Ready control naturals level D v ready (Nat.sub_le _ _)
  have allPrefix:=prefix_naturals_append A tape s v 4 steps (M^(2^128)) init initialPrefix through
  refine ⟨4+steps,by omega,?_,?_,allPrefix⟩
  · rw [runFrom_add,init]
    exact exit
  · rw [runFrom_add,init]
    exact normal

theorem repeat_entry_active_prefix {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (repeatProgram k)) (steps : ℕ)
    (status : (runFrom (repeatProgram k) A tape s steps).status=.running) :
    ∀t,t<steps → (runFrom (repeatProgram k) A tape s t).pc≠repeatLabel k 19 (by decide) :=
  runFrom_prefix_avoids_halt A tape s steps status _ 30 (repeat_code_19 k)

end SchurFormal.BFSRepeatVM
