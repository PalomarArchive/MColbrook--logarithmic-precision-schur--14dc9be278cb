module
public import Schur.NativeCircuitCompilerSequenceLayout
public import Schur.NativeCircuitCompilerCall
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : ℕ} {f g : (Fin B→ℕ)→Fin B→ℕ}
  {s t : (Fin B→ℕ)→Prop} {cp cq : (Fin B→ℕ)→ℕ}

theorem sequenceLeft_return_step (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (u : MachineState (sequenceProgram hB p q))
    (hp : u.pc=(sequenceLeftEmbedding hB p q).labels p.returnPC)
    (hs : u.status=.running) :
    transition (sequenceProgram hB p q) A tape u =
      {u with pc:=sequenceRightLabels (B:=B) p.program q.program 0} := by
  exact finiteBlock_return_step (shape:=sequenceShape B p.program q.program)
    (binaryConstants p.program q.program) (sequenceFallback hB p q)
    [] [sequenceRightBlock hB p q] (sequenceLeftBlock hB p q)
    (by intro b hb; simp at hb) A tape u hp hs

theorem sequenceRight_return_step (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (u : MachineState (sequenceProgram hB p q))
    (hp : u.pc=(sequenceRightEmbedding hB p q).labels q.returnPC)
    (hs : u.status=.running) :
    transition (sequenceProgram hB p q) A tape u =
      {u with pc:=sequenceReturn (B:=B) p.program q.program} := by
  apply finiteBlock_return_step (shape:=sequenceShape B p.program q.program)
    (binaryConstants p.program q.program) (sequenceFallback hB p q)
    [sequenceLeftBlock hB p q] [] (sequenceRightBlock hB p q) _ A tape u hp hs
  intro b hb i j
  simp only [List.mem_singleton] at hb
  subst b
  exact sequence_labels_disjoint p.program q.program i j

theorem sequenceProgram_evaluate (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq)
    (values : Fin B→ℕ) (hSafe : s values ∧ t (f values)) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (u : MachineState (sequenceProgram hB p q)) (hpc : u.pc=0)
    (hs : u.status=.running)
    (hvalues : ∀i,u.naturals
      (tableRegister (sequenceProgram hB p q) B (sequence_table_fits hB p q) i)=values i) :
    ∃steps,steps ≤ cp values+cq (f values)+2 ∧
      TableResult B (sequence_table_fits hB p q)
        (sequenceReturn (B:=B) p.program q.program) u
        (runFrom (sequenceProgram hB p q) A tape u steps) (g (f values)) := by
  let P:=sequenceProgram hB p q
  have hp0 : u.pc=(sequenceLeftEmbedding hB p q).labels 0 := by
    rw [sequenceLeft_entry_zero]
    exact hpc
  obtain ⟨a,ha,hp,hpOutside⟩:=tableEvaluator_subroutine_call hB p
    (sequence_table_fits hB p q) (sequenceLeftEmbedding hB p q)
    (fun pc hh=>hh) (sequenceLeft_table hB p q) values hSafe.1 A tape u hp0 hs hvalues
  let u1:=runFrom P A tape u a
  let u2 : MachineState P := {u1 with pc:=sequenceRightLabels (B:=B) p.program q.program 0}
  have hjumpP : runFrom P A tape u1 1=u2 :=
    sequenceLeft_return_step hB p q A tape u1 hp.pc hp.status
  have hvalues2 : ∀i,u2.naturals
      (tableRegister P B (sequence_table_fits hB p q) i)=f values i := hp.values
  obtain ⟨b,hb,hq,hqOutside⟩:=tableEvaluator_subroutine_call hB q
    (sequence_table_fits hB p q) (sequenceRightEmbedding hB p q)
    (fun pc hh=>hh) (sequenceRight_table hB p q) (f values) hSafe.2
    A tape u2 rfl hp.status hvalues2
  let u3:=runFrom P A tape u2 b
  let final : MachineState P := {u3 with pc:=sequenceReturn (B:=B) p.program q.program}
  have hjumpQ : runFrom P A tape u3 1=final :=
    sequenceRight_return_step hB p q A tape u3 hq.pc hq.status
  have hfirst : runFrom P A tape u (a+1)=u2 := by
    rw [runFrom_add]
    exact hjumpP
  have hsecond : runFrom P A tape u (a+1+b)=u3 := by
    rw [runFrom_add,hfirst]
  have hfinal : runFrom P A tape u (a+1+b+1)=final := by
    rw [runFrom_add,hsecond]
    exact hjumpQ
  refine ⟨a+1+b+1,by omega,?_⟩
  rw [hfinal]
  refine ⟨rfl,hq.status,hq.values,?_⟩
  exact ((hp.frame.trans (NaturalFrame.change_pc u1 _)).trans hq.frame).trans
    (NaturalFrame.change_pc u3 _)

@[expose] def sequenceEvaluator (hB : 3 ≤ B)
    (p : TableEvaluator B f s cp) (q : TableEvaluator B g t cq) :
    TableEvaluator B (fun values=>g (f values))
      (fun values=>s values ∧ t (f values))
      (fun values=>cp values+cq (f values)+2) where
  program:=sequenceProgram hB p q
  tableFits:=sequence_table_fits hB p q
  returnPC:=sequenceReturn (B:=B) p.program q.program
  returnCode:=sequenceProgram_code_return hB p q
  scalar:=sequenceProgram_scalar hB p q
  correct:=sequenceProgram_evaluate hB p q

end SchurFormal.NativeControl.Compiler
