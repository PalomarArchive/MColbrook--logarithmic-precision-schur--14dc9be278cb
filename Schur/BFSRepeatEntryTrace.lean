module
public import Schur.BFSRepeatTraceFold
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem repeat_trace_at_entry_return {inputOrder cap : ℕ} (k : LocalSplitKernel)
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
    (s : MachineState (repeatProgram k))
    (pc:s.pc=repeatLabel k 0 (by decide)) (status:s.status=.running)
    (ready:Ready (initializeAfter k s)) (steps:ℕ)
    (endPC:(runFrom (repeatProgram k) A tape s steps).pc=repeatLabel k 19 (by decide))
    (endStatus:(runFrom (repeatProgram k) A tape s steps).status=.running):
    traceAll (descriptorFits hook rows cols wordBits cap) A tape s steps ∧
      traceSum (descriptorCharge hook rows cols) A tape s steps≤budget-s.naturals 7 := by
  let u:=initializeAfter k s
  have initial:=initialize_steps k A tape s pc status
  obtain ⟨rest,retPC,retStatus,restFits,restCharge⟩:=repeat_trace_potential_fold k A tape hook rows cols
    wordBits D budget high Ready control bounded level D u ready (Nat.sub_le _ _)
  have no:=repeat_control_trace_zero k A tape s status hook rows cols wordBits 4 high (Or.inl ⟨pc,le_rfl⟩)
  have fits:traceAll (descriptorFits hook rows cols wordBits cap) A tape s (4+rest):=by
    apply traceAll_add _ A tape s 4 rest no.2
    rw [initial]
    exact restFits
  have firstPC:(runFrom (repeatProgram k) A tape s (4+rest)).pc=repeatLabel k 19 (by decide):=by
    rw [runFrom_add,initial]
    exact retPC
  have firstStatus:(runFrom (repeatProgram k) A tape s (4+rest)).status=.running:=by
    rw [runFrom_add,initial]
    exact retStatus
  have entry7:u.naturals 7=s.naturals 7:=by
    have n31:(7:Fin 256)≠31:=by decide
    have n30:(7:Fin 256)≠30:=by decide
    have n29:(7:Fin 256)≠29:=by decide
    have n23:(7:Fin 256)≠23:=by decide
    simp only [u,initializeAfter,Function.update_apply,if_neg n31,if_neg n30,if_neg n29,if_neg n23]
  have charge:traceSum (descriptorCharge hook rows cols) A tape s (4+rest)≤budget-s.naturals 7:=by
    rw [traceSum_add,no.1,zero_add,initial]
    exact restCharge.trans_eq (congrArg (fun z=>budget-z) entry7)
  exact repeat_trace_ledger_at_return k A tape s hook rows cols wordBits budget (4+rest) steps
    firstPC firstStatus endPC endStatus fits charge

end SchurFormal.BFSRepeatVM
