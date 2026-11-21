module
public import Schur.NativeCircuitCompilerCore

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3→ℕ)→ℕ} {safe : (Fin 3→ℕ)→Prop} {bound : (Fin 3→ℕ)→ℕ}

@[expose] def nodeShape (B : ℕ) (ev : Evaluator value safe bound) : ProgramShape where
  realRegisters := ev.program.realRegisters
  extraNaturals := B+ev.program.extraNaturals+1
  extraLabels := ev.program.extraLabels+6
  literals := ev.program.literals
@[expose] def nodeTable (B : ℕ) (ev : Evaluator value safe bound) (i : Fin B) :
    Fin ((nodeShape B ev).extraNaturals+3) := ⟨i.val,by dsimp [nodeShape];omega⟩
@[expose] def nodeZero (B : ℕ) (ev : Evaluator value safe bound) :
    Fin ((nodeShape B ev).extraNaturals+3) := ⟨B,by dsimp [nodeShape];omega⟩
@[expose] def nodeNaturals (B : ℕ) (ev : Evaluator value safe bound) :
    Fin (ev.program.extraNaturals+3)↪Fin ((nodeShape B ev).extraNaturals+3) :=
  labelOffset (B+1) (by dsimp [nodeShape];omega)
@[expose] def nodeLabels (B : ℕ) (ev : Evaluator value safe bound) :
    Fin (ev.program.extraLabels+1)↪Fin ((nodeShape B ev).extraLabels+1) :=
  labelOffset 4 (by dsimp [nodeShape];omega)
@[expose] def nodePrefix (B : ℕ) (ev : Evaluator value safe bound) (i : Fin 4) :
    Fin ((nodeShape B ev).extraLabels+1) := ⟨i.val,by dsimp [nodeShape];omega⟩
@[expose] def nodeSave (B : ℕ) (ev : Evaluator value safe bound) :
    Fin ((nodeShape B ev).extraLabels+1) :=
  ⟨ev.program.extraLabels+5,by dsimp [nodeShape];omega⟩
@[expose] def nodeReturn (B : ℕ) (ev : Evaluator value safe bound) :
    Fin ((nodeShape B ev).extraLabels+1) :=
  ⟨ev.program.extraLabels+6,by dsimp [nodeShape];omega⟩
@[expose] def nodePrefixCode (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (i : Fin 4) : ShapeCode (nodeShape B ev) :=
  match i.val with
  | 0 => .natural (nodeZero B ev) 0 (nodePrefix B ev 1)
  | 1 => .naturalArithmetic .add (nodeNaturals B ev (inputRegister ev.program 0))
      (nodeTable B ev (sources 0)) (nodeZero B ev) (nodePrefix B ev 2)
  | 2 => .naturalArithmetic .add (nodeNaturals B ev (inputRegister ev.program 1))
      (nodeTable B ev (sources 1)) (nodeZero B ev) (nodePrefix B ev 3)
  | _ => .naturalArithmetic .add (nodeNaturals B ev (inputRegister ev.program 2))
      (nodeTable B ev (sources 2)) (nodeZero B ev) (nodeLabels B ev 0)
@[expose] def nodeFallback (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B)
    (pc : Fin ((nodeShape B ev).extraLabels+1)) : ShapeCode (nodeShape B ev) :=
  if hp : pc.val<4 then nodePrefixCode B ev sources ⟨pc.val,hp⟩ else
    if pc=nodeSave B ev then .naturalArithmetic .add (nodeTable B ev dst)
      (nodeNaturals B ev ev.output) (nodeZero B ev) (nodeReturn B ev)
    else .halt 0
@[expose] def nodeBlock (B : ℕ) (ev : Evaluator value safe bound) :
    FiniteBlock (nodeShape B ev) where
  source := ev.program
  reals := Function.Embedding.refl _
  naturals := nodeNaturals B ev
  labels := nodeLabels B ev
  literals := Function.Embedding.refl _
  returnLabel := ev.returnPC
  returnBase := ev.output
  returnCode := ev.returnCode
  continuation := nodeSave B ev
@[expose] def nodeProgram (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B) : Program :=
  linkedProgram (nodeShape B ev) ev.program.constants (nodeFallback B ev sources dst) [nodeBlock B ev]
@[expose] def nodeEmbedding (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B) :
    SubroutineEmbedding ev.program (nodeProgram B ev sources dst) :=
  finiteBlockEmbedding (s := nodeShape B ev) ev.program.constants
    (nodeFallback B ev sources dst) [] [] (nodeBlock B ev) (fun _=>rfl)
    (by intro b hb;simp at hb)

theorem nodeTable_ne_native (B : ℕ) (ev : Evaluator value safe bound)
    (i : Fin B) (j : Fin (ev.program.extraNaturals+3)) :
    nodeTable B ev i ≠ nodeNaturals B ev j := by
  intro h
  have hv:=congrArg Fin.val h
  change i.val=B+1+j.val at hv
  omega
theorem nodeZero_ne_native (B : ℕ) (ev : Evaluator value safe bound)
    (j : Fin (ev.program.extraNaturals+3)) : nodeZero B ev ≠ nodeNaturals B ev j := by
  intro h
  have hv:=congrArg Fin.val h
  change B=B+1+j.val at hv
  omega
theorem nodeTable_ne_zero (B : ℕ) (ev : Evaluator value safe bound) (i : Fin B) :
    nodeTable B ev i ≠ nodeZero B ev := by
  intro h
  have hv:=congrArg Fin.val h
  change i.val=B at hv
  omega
theorem node_program_prefix (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B) (i : Fin 4) :
    (nodeProgram B ev sources dst).code (nodePrefix B ev i)=nodePrefixCode B ev sources i := by
  apply (linkedCode_fallback (shape := nodeShape B ev) _ [nodeBlock B ev] _ ?_).trans
  · simp [nodeFallback,nodePrefix,i.isLt]
  · intro b hb j heq
    simp only [List.mem_singleton] at hb
    subst b
    have hv:=congrArg Fin.val heq
    change 4+j.val=i.val at hv
    omega
theorem node_program_after (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B)
    (pc : Fin ((nodeShape B ev).extraLabels+1)) (hpc : ev.program.extraLabels+5 ≤ pc.val) :
    (nodeProgram B ev sources dst).code pc=nodeFallback B ev sources dst pc := by
  apply linkedCode_fallback (shape := nodeShape B ev)
  intro b hb j heq
  simp only [List.mem_singleton] at hb
  subst b
  have hv:=congrArg Fin.val heq
  change 4+j.val=pc.val at hv
  have hj : j.val<ev.program.extraLabels+1:=j.isLt
  omega
theorem node_program_save (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B) :
    (nodeProgram B ev sources dst).code (nodeSave B ev)=
      .naturalArithmetic .add (nodeTable B ev dst) (nodeNaturals B ev ev.output)
        (nodeZero B ev) (nodeReturn B ev) := by
  rw [node_program_after B ev sources dst _ (by change _ ≤ ev.program.extraLabels+5;omega)]
  simp [nodeFallback,nodeSave]
theorem node_program_return (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B) :
    (nodeProgram B ev sources dst).code (nodeReturn B ev)=.halt 0 := by
  rw [node_program_after B ev sources dst _ (by change _ ≤ ev.program.extraLabels+6;omega)]
  simp [nodeFallback,nodeReturn,nodeSave]
theorem nodeProgram_scalar (B : ℕ) (ev : Evaluator value safe bound)
    (sources : Fin 3→Fin B) (dst : Fin B) (pc) :
    ScalarOnly ((nodeProgram B ev sources dst).code pc) := by
  apply linkedCode_scalar (shape := nodeShape B ev)
  · intro i
    unfold nodeFallback
    split
    · unfold nodePrefixCode
      split <;> trivial
    · split <;> trivial
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact ev.scalar

#print axioms nodeTable_ne_native
#print axioms nodeZero_ne_native
#print axioms nodeTable_ne_zero
#print axioms node_program_prefix
#print axioms node_program_after
#print axioms node_program_save
#print axioms node_program_return
#print axioms nodeProgram_scalar
end SchurFormal.NativeControl.Compiler
