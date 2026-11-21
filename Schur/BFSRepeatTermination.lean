module
public import Schur.BFSRepeatPhases
public import Schur.ExecutionComposition
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

/-- The repeat controller reaches this state before each scalar/depth test. -/
structure RepeatLoopControl (k : LocalSplitKernel)
    (s : MachineState (repeatProgram k)) (D : ℕ) : Prop where
  pc : s.pc=repeatLabel k 4 (by decide)
  status : s.status=.running
  depth : s.naturals 59=D
  within : s.naturals 58≤D
  zero : s.naturals 30=0
  one : s.naturals 31=1
  two : s.naturals 29=2
  flag : s.naturals 23=0

/-- A level call returns to the actual controller's flag test. -/
structure RepeatLevelControl (k : LocalSplitKernel)
    (initial current : MachineState (repeatProgram k)) : Prop where
  pc : current.pc=repeatLabel k 10 (by decide)
  status : current.status=.running
  level : current.naturals 58=initial.naturals 58
  zero : current.naturals 30=0
  one : current.naturals 31=1
  flag : current.naturals 23=0 ∨ current.naturals 23=1

theorem repeat_scalar_exit {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (repeatProgram k)) (D : ℕ) (h : RepeatLoopControl k s D)
    (scalar : s.naturals 8=s.naturals 0) :
    let out:=runFrom (repeatProgram k) A tape s 1
    out.pc=repeatLabel k 19 (by decide) ∧ out.status=.running ∧ out.naturals 23=0 := by
  rw [scalar_test_steps k A tape s h.pc h.status]
  simp [scalarTestAfter,scalar,h.status,h.flag]

theorem repeat_depth_exit {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (repeatProgram k)) (D : ℕ) (h : RepeatLoopControl k s D)
    (notScalar : s.naturals 8≠s.naturals 0) (depth : D≤s.naturals 58) :
    let out:=runFrom (repeatProgram k) A tape s 3
    out.pc=repeatLabel k 19 (by decide) ∧ out.status=.running ∧ out.naturals 23=1 := by
  let mid:=scalarTestAfter k s
  have first:runFrom (repeatProgram k) A tape s 1=mid:=scalar_test_steps k A tape s h.pc h.status
  have mpc:mid.pc=repeatLabel k 5 (by decide):=by simp [mid,scalarTestAfter,notScalar]
  have within:s.naturals 59≤s.naturals 58:=h.depth.trans_le depth
  have tail:=depth_reject_steps k A tape mid mpc h.status within
  have execution:runFrom (repeatProgram k) A tape s 3=rejectAfter k mid:=by
    change runFrom (repeatProgram k) A tape s (1+2)=_
    rw [runFrom_add,first,tail]
  dsimp only
  rw [execution]
  exact ⟨rfl,h.status,by simp [rejectAfter]⟩

/-- The only provider is one concrete level call. The induction accounts for
every controller instruction, scalar exit and prescribed depth rejection. -/
theorem repeat_loop_terminates {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (D levelBudget : ℕ) (Ready : MachineState (repeatProgram k) → Prop)
    (control : ∀s,Ready s → RepeatLoopControl k s D)
    (level : ∀s,Ready s → s.naturals 8≠s.naturals 0 → s.naturals 58<D →
      ∃steps≤levelBudget,
        let q:=runFrom (repeatProgram k) A tape s steps
        RepeatLevelControl k s q ∧ (q.naturals 23=0 → Ready (continueAfter k q)))
    (fuel : ℕ) (s : MachineState (repeatProgram k)) (ready : Ready s)
    (room : D-s.naturals 58≤fuel) :
    ∃steps≤fuel*(levelBudget+2)+3,
      let out:=runFrom (repeatProgram k) A tape s steps
      out.pc=repeatLabel k 19 (by decide) ∧ out.status=.running ∧
        (out.naturals 23=0 ∨ out.naturals 23=1) := by
  induction fuel generalizing s with
  | zero =>
    have h:=control s ready
    by_cases scalar:s.naturals 8=s.naturals 0
    · have out:=repeat_scalar_exit k A tape s D h scalar
      exact ⟨1,by omega,out.1,out.2.1,Or.inl out.2.2⟩
    · have out:=repeat_depth_exit k A tape s D h scalar (by omega)
      exact ⟨3,by omega,out.1,out.2.1,Or.inr out.2.2⟩
  | succ fuel ih =>
    have h:=control s ready
    by_cases scalar:s.naturals 8=s.naturals 0
    · have out:=repeat_scalar_exit k A tape s D h scalar
      refine ⟨1,by omega,out.1,out.2.1,Or.inl out.2.2⟩
    · by_cases reached:D≤s.naturals 58
      · have out:=repeat_depth_exit k A tape s D h scalar reached
        exact ⟨3,by omega,out.1,out.2.1,Or.inr out.2.2⟩
      · obtain ⟨steps,hsteps,call,next⟩:=level s ready scalar (by omega)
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
          obtain ⟨rest,hrest,exit⟩:=ih (continueAfter k q) nextReady nextRoom
          refine ⟨steps+(2+rest),?_,?_⟩
          · nlinarith only [hsteps,hrest]
          · rw [runFrom_add,runFrom_add,resume]
            exact exit
        · have abort:=exception_return_steps k A tape q call.pc call.status call.zero normal
          refine ⟨steps+1,?_,?_⟩
          · nlinarith only [hsteps]
          · rw [runFrom_add,abort]
            refine ⟨rfl,call.status,Or.inr ?_⟩
            rcases call.flag with hzero | hone
            · exact False.elim (normal hzero)
            · exact hone

end SchurFormal.BFSRepeatVM
