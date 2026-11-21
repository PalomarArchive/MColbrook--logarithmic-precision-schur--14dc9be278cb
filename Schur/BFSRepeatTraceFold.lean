module
public import Schur.BFSRepeatControlTrace
public import Schur.BFSRepeatTermination
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem repeat_trace_potential_fold {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (hook : Fin ((repeatProgram k).extraLabels+1))
    (rows cols : Fin ((repeatProgram k).extraNaturals+3)) (wordBits D budget : ℕ)
    (high : 20≤hook.val) (Ready : MachineState (repeatProgram k)→Prop)
    (control : ∀s,Ready s → RepeatLoopControl k s D)
    (bounded : ∀s,Ready s → s.naturals 7≤budget)
    (level : ∀s,Ready s → s.naturals 8≠s.naturals 0 → s.naturals 58<D →
      ∃steps,
        let q:=runFrom (repeatProgram k) A tape s steps
        RepeatLevelControl k s q ∧
        (q.naturals 23=0 → Ready (continueAfter k q)) ∧
        traceAll (descriptorFits hook rows cols wordBits cap) A tape s steps ∧
        traceSum (descriptorCharge hook rows cols) A tape s steps≤budget-s.naturals 7 ∧
        (q.naturals 23=0 → s.naturals 7≤q.naturals 7 ∧
          traceSum (descriptorCharge hook rows cols) A tape s steps≤q.naturals 7-s.naturals 7))
    (fuel : ℕ) (s : MachineState (repeatProgram k)) (ready : Ready s)
    (room : D-s.naturals 58≤fuel) :
    ∃steps,
      let out:=runFrom (repeatProgram k) A tape s steps
      out.pc=repeatLabel k 19 (by decide) ∧ out.status=.running ∧
        traceAll (descriptorFits hook rows cols wordBits cap) A tape s steps ∧
        traceSum (descriptorCharge hook rows cols) A tape s steps≤budget-s.naturals 7 := by
  induction fuel generalizing s with
  | zero =>
    have h:=control s ready
    by_cases scalar:s.naturals 8=s.naturals 0
    · have exit:=repeat_scalar_exit k A tape s D h scalar
      have no:=repeat_control_trace_zero k A tape s h.status hook rows cols wordBits 1 high
        (Or.inr (Or.inl ⟨h.pc,by decide⟩))
      exact ⟨1,exit.1,exit.2.1,no.2,by rw [no.1];omega⟩
    · have exit:=repeat_depth_exit k A tape s D h scalar (by omega)
      have no:=repeat_control_trace_zero k A tape s h.status hook rows cols wordBits 3 high
        (Or.inr (Or.inl ⟨h.pc,by decide⟩))
      exact ⟨3,exit.1,exit.2.1,no.2,by rw [no.1];omega⟩
  | succ fuel ih =>
    have h:=control s ready
    by_cases scalar:s.naturals 8=s.naturals 0
    · have exit:=repeat_scalar_exit k A tape s D h scalar
      have no:=repeat_control_trace_zero k A tape s h.status hook rows cols wordBits 1 high
        (Or.inr (Or.inl ⟨h.pc,by decide⟩))
      exact ⟨1,exit.1,exit.2.1,no.2,by rw [no.1];omega⟩
    · by_cases reached:D≤s.naturals 58
      · have exit:=repeat_depth_exit k A tape s D h scalar reached
        have no:=repeat_control_trace_zero k A tape s h.status hook rows cols wordBits 3 high
          (Or.inr (Or.inl ⟨h.pc,by decide⟩))
        exact ⟨3,exit.1,exit.2.1,no.2,by rw [no.1];omega⟩
      · obtain ⟨first,call,next,firstFits,firstCap,firstNormal⟩:=level s ready scalar (by omega)
        let q:=runFrom (repeatProgram k) A tape s first
        by_cases normal:q.naturals 23=0
        · have resume:=continue_steps k A tape q call.pc call.status call.zero call.one normal
          have nextReady:=next normal
          have nextRoom:D-(continueAfter k q).naturals 58≤fuel:=by
            have count:(continueAfter k q).naturals 58=s.naturals 58+1:=by
              change q.naturals 58+1=s.naturals 58+1
              exact congrArg (fun z=>z+1) call.level
            rw [count]
            omega
          obtain ⟨rest,endPC,endStatus,endFits,endCharge⟩:=ih (continueAfter k q) nextReady nextRoom
          have no:=repeat_control_trace_zero k A tape q call.status hook rows cols wordBits 2 high
            (Or.inr (Or.inr ⟨call.pc,le_rfl⟩))
          have tailFits:=traceAll_add (descriptorFits hook rows cols wordBits cap) A tape q 2 rest no.2
            (by rw [resume];exact endFits)
          have fullFits:=traceAll_add (descriptorFits hook rows cols wordBits cap) A tape s first (2+rest) firstFits tailFits
          refine ⟨first+(2+rest),?_,?_,fullFits,?_⟩
          · rw [runFrom_add,runFrom_add,resume];exact endPC
          · rw [runFrom_add,runFrom_add,resume];exact endStatus
          · rw [traceSum_add,traceSum_add,no.1,zero_add,resume]
            have firstMono:s.naturals 7≤q.naturals 7:=(firstNormal normal).1
            have firstSpent:traceSum (descriptorCharge hook rows cols) A tape s first≤q.naturals 7-s.naturals 7:=
              (firstNormal normal).2
            have capNext:=bounded (continueAfter k q) nextReady
            have unchanged:(continueAfter k q).naturals 7=q.naturals 7:=by
              have ne:(7:Fin ((repeatProgram k).extraNaturals+3))≠58:=by
                intro eq
                have v:=congrArg Fin.val eq
                change (7:ℕ)=58 at v
                omega
              simp only [continueAfter,Function.update_apply,if_neg ne]
            rw [unchanged] at endCharge capNext
            change traceSum (descriptorCharge hook rows cols) A tape s first+
              traceSum (descriptorCharge hook rows cols) A tape (continueAfter k q) rest≤budget-s.naturals 7
            omega
        · have abort:=exception_return_steps k A tape q call.pc call.status call.zero normal
          have no:=repeat_control_trace_zero k A tape q call.status hook rows cols wordBits 1 high
            (Or.inr (Or.inr ⟨call.pc,by decide⟩))
          refine ⟨first+1,?_,?_,traceAll_add _ A tape s first 1 firstFits no.2,?_⟩
          · rw [runFrom_add,abort]
          · rw [runFrom_add,abort];exact call.status
          · rw [traceSum_add,no.1,add_zero];exact firstCap

theorem repeat_trace_ledger_at_return {inputOrder cap : ℕ} (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (repeatProgram k))
    (hook : Fin ((repeatProgram k).extraLabels+1))
    (rows cols : Fin ((repeatProgram k).extraNaturals+3)) (wordBits budget first second : ℕ)
    (pcFirst:(runFrom (repeatProgram k) A tape s first).pc=repeatLabel k 19 (by decide))
    (statusFirst:(runFrom (repeatProgram k) A tape s first).status=.running)
    (pcSecond:(runFrom (repeatProgram k) A tape s second).pc=repeatLabel k 19 (by decide))
    (statusSecond:(runFrom (repeatProgram k) A tape s second).status=.running)
    (fits:traceAll (descriptorFits hook rows cols wordBits cap) A tape s first)
    (charge:traceSum (descriptorCharge hook rows cols) A tape s first≤budget-s.naturals 7):
    traceAll (descriptorFits hook rows cols wordBits cap) A tape s second ∧
      traceSum (descriptorCharge hook rows cols) A tape s second≤budget-s.naturals 7 := by
  have same:=active_return_time_unique A tape s (repeatLabel k 19 (by decide)) 30 (repeat_code_19 k)
    first second pcFirst statusFirst pcSecond statusSecond
  rw [←same]
  exact ⟨fits,charge⟩

end SchurFormal.BFSRepeatVM
