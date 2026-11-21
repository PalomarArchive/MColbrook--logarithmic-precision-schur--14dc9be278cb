module
public import Schur.NativeCircuitCompilerNodeLayout

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}

@[expose] def nodePrepared (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B)
    (s : MachineState (nodeProgram B ev sources dst)) :
    MachineState (nodeProgram B ev sources dst) :=
  {s with
    pc := nodeLabels B ev 0
    naturals := Function.update (Function.update (Function.update
      (Function.update s.naturals (nodeZero B ev) 0)
      (nodeNaturals B ev (inputRegister ev.program 0)) (s.naturals (nodeTable B ev (sources 0))))
      (nodeNaturals B ev (inputRegister ev.program 1)) (s.naturals (nodeTable B ev (sources 1))))
      (nodeNaturals B ev (inputRegister ev.program 2)) (s.naturals (nodeTable B ev (sources 2)))}

theorem nodePrepared_table (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B)
    (s : MachineState (nodeProgram B ev sources dst)) (i : Fin B) :
    (nodePrepared B ev sources dst s).naturals (nodeTable B ev i)=s.naturals (nodeTable B ev i) := by
  simp [nodePrepared,nodeTable_ne_native,nodeTable_ne_zero]

theorem nodePrepared_zero (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B)
    (s : MachineState (nodeProgram B ev sources dst)) :
    (nodePrepared B ev sources dst s).naturals (nodeZero B ev)=0 := by
  simp [nodePrepared,nodeZero_ne_native]

theorem nodePrepared_arguments (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B)
    (s : MachineState (nodeProgram B ev sources dst)) (i : Fin 3) :
    (nodePrepared B ev sources dst s).naturals
        (nodeNaturals B ev (inputRegister ev.program i))=s.naturals (nodeTable B ev (sources i)) := by
  fin_cases i
  all_goals simp [nodePrepared,(nodeNaturals B ev).injective.eq_iff,inputRegister]

theorem nodePrepared_frame (B : ℕ) (hB : 3 ≤ B) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B)
    (s : MachineState (nodeProgram B ev sources dst)) :
    NaturalFrame s (nodePrepared B ev sources dst s) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · intro i
    exact nodePrepared_table B ev sources dst s ⟨i.val,by omega⟩

theorem nodePrepared_bound (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B)
    (s : MachineState (nodeProgram B ev sources dst)) (M : ℕ)
    (hM : ∀r,s.naturals r ≤ M) :
    ∀r,(nodePrepared B ev sources dst s).naturals r ≤ M := by
  intro r
  simp only [nodePrepared,Function.update_apply]
  split_ifs <;> first | exact hM _ | omega

theorem nodePrefix_steps (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3 → Fin B) (dst : Fin B) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (nodeProgram B ev sources dst)) (hpc : s.pc=0)
    (hs : s.status=.running) :
    runFrom (nodeProgram B ev sources dst) A tape s 4=nodePrepared B ev sources dst s := by
  have hp : s.pc=nodePrefix B ev 0 := hpc
  have hc0 := node_program_prefix B ev sources dst 0
  have hc1 := node_program_prefix B ev sources dst 1
  have hc2 := node_program_prefix B ev sources dst 2
  have hc3 := node_program_prefix B ev sources dst 3
  simp only [nodePrefixCode] at hc0 hc1 hc2 hc3
  simp [runFrom,transition,hp,hs,hc0,hc1,hc2,hc3,nodePrepared,
    nodeTable_ne_native,nodeZero_ne_native,nodeTable_ne_zero,naturalOperation]

#print axioms nodePrepared_table
#print axioms nodePrepared_zero
#print axioms nodePrepared_arguments
#print axioms nodePrepared_frame
#print axioms nodePrepared_bound
#print axioms nodePrefix_steps
end SchurFormal.NativeControl.Compiler
