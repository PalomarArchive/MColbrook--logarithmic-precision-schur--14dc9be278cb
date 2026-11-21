module
public import Schur.BFSRepeatBounds
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem repeat_loop_bounded_safe {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (D levelBudget M : ℕ) (hM : 2≤M)
    (literal : NativeLiteralBound (repeatProgram k) M)
    (Safe : (ℕ→BinaryFloat) → Prop)
    (Ready : MachineState (repeatProgram k) → Prop)
    (control : ∀s,Ready s → RepeatLoopControl k s D)
    (naturals : ∀s,Ready s → ∀r,s.naturals r≤M)
    (safety : ∀s,Ready s → Safe s.memory)
    (level : ∀s,Ready s → s.naturals 8≠s.naturals 0 → s.naturals 58<D →
      ∃steps≤levelBudget,
        let q:=runFrom (repeatProgram k) A tape s steps
        RepeatLevelControl k s q ∧ (q.naturals 23=0 → Ready (continueAfter k q)) ∧
          (∀r,q.naturals r≤M) ∧
          (∀t,t≤steps → ∀r,(runFrom (repeatProgram k) A tape s t).naturals r≤M^(2^128)) ∧
          Safe q.memory)
    (fuel : ℕ) (s : MachineState (repeatProgram k)) (ready : Ready s)
    (room : D-s.naturals 58≤fuel) :
    ∃steps≤fuel*(levelBudget+2)+3,
      let out:=runFrom (repeatProgram k) A tape s steps
      RepeatExitWithOrigin k Ready out ∧ (∀r,out.naturals r≤M) ∧
        (∀t,t≤steps → ∀r,(runFrom (repeatProgram k) A tape s t).naturals r≤M^(2^128)) ∧ Safe out.memory := by
  induction fuel generalizing s with
  | zero =>
    have h:=control s ready
    have sn:=naturals s ready
    have stSafe:=safety s ready
    by_cases scalar:s.naturals 8=s.naturals 0
    · have execution:runFrom (repeatProgram k) A tape s 1={s with pc:=repeatLabel k 19 (by decide)}:=by
        rw [scalar_test_steps k A tape s h.pc h.status]
        simp only [scalarTestAfter,ite_eq_left scalar]
      refine ⟨1,by omega,?_,?_,repeat_short_natural_prefix k A tape s M hM literal sn 1 (by decide),?_⟩
      · rw [execution]
        exact ⟨rfl,h.status,Or.inl h.flag,fun _=>⟨s,ready,scalar,rfl⟩⟩
      · rw [execution]
        exact sn
      · rw [execution]
        exact stSafe
    · have execution:=repeat_depth_exit_state k A tape s D h scalar (by omega)
      have flag:(rejectAfter k (scalarTestAfter k s)).naturals 23=1:=by simp [rejectAfter]
      refine ⟨3,by omega,?_,?_,repeat_short_natural_prefix k A tape s M hM literal sn 3 (by decide),?_⟩
      · rw [execution]
        refine ⟨rfl,h.status,Or.inr flag,?_⟩
        intro normal
        omega
      · rw [execution]
        exact reject_natural_reset k _ M (by omega) sn
      · rw [execution]
        exact stSafe
  | succ fuel ih =>
    have h:=control s ready
    have sn:=naturals s ready
    have stSafe:=safety s ready
    by_cases scalar:s.naturals 8=s.naturals 0
    · have execution:runFrom (repeatProgram k) A tape s 1={s with pc:=repeatLabel k 19 (by decide)}:=by
        rw [scalar_test_steps k A tape s h.pc h.status]
        simp only [scalarTestAfter,ite_eq_left scalar]
      refine ⟨1,by omega,?_,?_,repeat_short_natural_prefix k A tape s M hM literal sn 1 (by decide),?_⟩
      · rw [execution]
        exact ⟨rfl,h.status,Or.inl h.flag,fun _=>⟨s,ready,scalar,rfl⟩⟩
      · rw [execution]
        exact sn
      · rw [execution]
        exact stSafe
    · by_cases reached:D≤s.naturals 58
      · have execution:=repeat_depth_exit_state k A tape s D h scalar reached
        have flag:(rejectAfter k (scalarTestAfter k s)).naturals 23=1:=by simp [rejectAfter]
        refine ⟨3,by omega,?_,?_,repeat_short_natural_prefix k A tape s M hM literal sn 3 (by decide),?_⟩
        · rw [execution]
          refine ⟨rfl,h.status,Or.inr flag,?_⟩
          intro normal
          omega
        · rw [execution]
          exact reject_natural_reset k _ M (by omega) sn
        · rw [execution]
          exact stSafe
      · obtain ⟨steps,hsteps,call,next,qn,through,qSafe⟩:=level s ready scalar (by omega)
        let q:=runFrom (repeatProgram k) A tape s steps
        by_cases normal:q.naturals 23=0
        · have resume:=continue_steps k A tape q call.pc call.status call.zero call.one normal
          have nextReady:Ready (continueAfter k q):=next normal
          have nextRoom:D-(continueAfter k q).naturals 58≤fuel:=by
            have count:(continueAfter k q).naturals 58=s.naturals 58+1:=by
              change q.naturals 58+1=s.naturals 58+1
              exact congrArg (fun z=>z+1) call.level
            rw [count]
            omega
          obtain ⟨rest,hrest,exit,en,et,endSafe⟩:=ih (continueAfter k q) nextReady nextRoom
          have short:=repeat_short_natural_prefix k A tape q M hM literal qn 2 (by decide)
          have tail:=prefix_naturals_append A tape q (continueAfter k q) 2 rest (M^(2^128)) resume short et
          have whole:=prefix_naturals_append A tape s q steps (2+rest) (M^(2^128)) rfl through tail
          refine ⟨steps+(2+rest),?_,?_,?_,whole,?_⟩
          · nlinarith only [hsteps,hrest]
          · rw [runFrom_add,runFrom_add,resume]
            exact exit
          · rw [runFrom_add,runFrom_add,resume]
            exact en
          · rw [runFrom_add,runFrom_add,resume]
            exact endSafe
        · have abort:=exception_return_steps k A tape q call.pc call.status call.zero normal
          have flag:q.naturals 23=1:=by rcases call.flag with hz|ho;exact False.elim (normal hz);exact ho
          have short:=repeat_short_natural_prefix k A tape q M hM literal qn 1 (by decide)
          have whole:=prefix_naturals_append A tape s q steps 1 (M^(2^128)) rfl through short
          refine ⟨steps+1,?_,?_,?_,whole,?_⟩
          · nlinarith only [hsteps]
          · rw [runFrom_add,abort]
            refine ⟨rfl,call.status,Or.inr flag,?_⟩
            intro normalExit
            change q.naturals 23=0 at normalExit
            omega
          · rw [runFrom_add,abort]
            exact qn
          · rw [runFrom_add,abort]
            exact qSafe

end SchurFormal.BFSRepeatVM
