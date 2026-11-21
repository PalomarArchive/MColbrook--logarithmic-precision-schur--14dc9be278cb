module
public import Schur.NativeExpressionCompilerBinaryLayout

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {v₁ v₂ : (Fin 3 → ℕ) → ℕ}
  {s₁ s₂ : (Fin 3 → ℕ) → Prop} {c₁ c₂ : (Fin 3 → ℕ) → ℕ}

theorem binaryLeft_return_step (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (binaryProgram p q op))
    (hp : s.pc = (binaryLeftEmbedding p q op).labels p.returnPC)
    (hs : s.status = .running) :
    transition (binaryProgram p q op) A tape s =
      {s with pc := (binaryRightEmbedding p q op).labels 0} := by
  exact finiteBlock_return_step (shape := binaryShape p.program q.program)
    (binaryConstants p.program q.program) (binaryFallback p q op) [] [binaryRightBlock p q]
    (binaryLeftBlock p q) (by intro b hb; simp at hb) A tape s hp hs

theorem binaryRight_return_step (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (binaryProgram p q op))
    (hp : s.pc = (binaryRightEmbedding p q op).labels q.returnPC)
    (hs : s.status = .running) :
    transition (binaryProgram p q op) A tape s =
      {s with pc := binaryTail p.program q.program} := by
  exact finiteBlock_return_step (shape := binaryShape p.program q.program)
    (binaryConstants p.program q.program) (binaryFallback p q op) [binaryLeftBlock p q] []
    (binaryRightBlock p q) (by
      intro b hb i j
      simp only [List.mem_singleton] at hb
      subst b
      exact binary_labels_disjoint p.program q.program i j) A tape s hp hs

structure BinaryReady (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (args : Fin 3 → ℕ)
    (s t : MachineState (binaryProgram p q op)) : Prop where
  pc : t.pc = binaryTail p.program q.program
  status : t.status = .running
  left : t.naturals (binaryLeftNaturals p.program q.program p.output) = v₁ args
  right : t.naturals (binaryRightNaturals p.program q.program q.output) = v₂ args
  frame : NaturalFrame s t

theorem binaryChildren_evaluate (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (args : Fin 3 → ℕ) (hpSafe : s₁ args) (hqSafe : s₂ args)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (binaryProgram p q op)) (hpc : s.pc = 0)
    (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (inputRegister (binaryProgram p q op) i) = args i) :
    ∃ steps : ℕ, steps ≤ c₁ args + c₂ args + 2 ∧
      BinaryReady p q op args s (runFrom (binaryProgram p q op) A tape s steps) := by
  have hpStart : s.pc = (binaryLeftEmbedding p q op).labels 0 := by
    rw [binaryLeft_entry_zero p q op]
    exact hpc
  obtain ⟨kp, hkp, hP, hPoutside⟩ := evaluator_subroutine_call p (binaryLeftEmbedding p q op)
    (fun pc h => h) (binaryLeftEmbedding_inputs p q op) args hpSafe A tape s hpStart hs hargs
  let t1 := runFrom (binaryProgram p q op) A tape s kp
  let t2 : MachineState (binaryProgram p q op) :=
    {t1 with pc := (binaryRightEmbedding p q op).labels 0}
  have hJumpP : runFrom (binaryProgram p q op) A tape s (kp + 1) = t2 := by
    rw [runFrom_add]
    change transition (binaryProgram p q op) A tape t1 = t2
    exact binaryLeft_return_step p q op A tape t1 hP.pc hP.status
  have hframe2 : NaturalFrame s t2 :=
    hP.frame.trans (NaturalFrame.change_pc t1 _)
  have hargs2 : ∀ i : Fin 3,
      t2.naturals (inputRegister (binaryProgram p q op) i) = args i :=
    fun i => (hframe2.inputs i).trans (hargs i)
  obtain ⟨kq, hkq, hQ, hQoutside⟩ := evaluator_subroutine_call q (binaryRightEmbedding p q op)
    (fun pc h => h) (binaryRightEmbedding_inputs p q op) args hqSafe A tape t2 rfl hP.status hargs2
  let t3 := runFrom (binaryProgram p q op) A tape t2 kq
  let t4 : MachineState (binaryProgram p q op) :=
    {t3 with pc := binaryTail p.program q.program}
  have hJumpQ : runFrom (binaryProgram p q op) A tape t2 (kq + 1) = t4 := by
    rw [runFrom_add]
    change transition (binaryProgram p q op) A tape t3 = t4
    exact binaryRight_return_step p q op A tape t3 hQ.pc hQ.status
  have hvalueP : t3.naturals (binaryLeftNaturals p.program q.program p.output) = v₁ args :=
    (hQoutside _ (binaryRight_avoids_left_output p q op)).trans hP.value
  have hframe4 : NaturalFrame s t4 :=
    (hframe2.trans hQ.frame).trans (NaturalFrame.change_pc t3 _)
  have hrun : runFrom (binaryProgram p q op) A tape s (kp + 1 + kq + 1) = t4 := by
    rw [show kp + 1 + kq + 1 = (kp + 1) + (kq + 1) by omega, runFrom_add, hJumpP, hJumpQ]
  refine ⟨kp + 1 + kq + 1, by omega, ?_⟩
  rw [hrun]
  exact ⟨rfl, hQ.status, hvalueP, hQ.value, hframe4⟩

theorem binaryProgram_evaluate (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (hdiv : op ≠ .div) (hmod : op ≠ .mod)
    (args : Fin 3 → ℕ) (hpSafe : s₁ args) (hqSafe : s₂ args)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (binaryProgram p q op)) (hpc : s.pc = 0)
    (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (inputRegister (binaryProgram p q op) i) = args i) :
    ∃ steps : ℕ, steps ≤ c₁ args + c₂ args + 3 ∧
      EvaluationResult (binaryOutput p.program q.program) (binaryReturn p.program q.program)
        s (runFrom (binaryProgram p q op) A tape s steps)
          (naturalOperation op (v₁ args) (v₂ args)) := by
  obtain ⟨steps, hsteps, hready⟩ := binaryChildren_evaluate p q op args hpSafe hqSafe A tape s hpc hs hargs
  let t := runFrom (binaryProgram p q op) A tape s steps
  have hcode : (binaryProgram p q op).code t.pc =
      .naturalArithmetic op (binaryOutput p.program q.program)
        (binaryLeftNaturals p.program q.program p.output)
        (binaryRightNaturals p.program q.program q.output) (binaryReturn p.program q.program) := by
    rw [hready.pc]
    exact binaryProgram_code_tail p q op
  have htail := naturalArithmetic_result A tape t hready.status op
    (binaryOutput p.program q.program)
    (binaryLeftNaturals p.program q.program p.output)
    (binaryRightNaturals p.program q.program q.output)
    (binaryReturn p.program q.program) (by change 3 ≤ 3; omega) hcode (by
      intro h
      rcases h with h | h
      · exact (hdiv h).elim
      · exact (hmod h).elim)
  refine ⟨steps + 1, by omega, ?_⟩
  change EvaluationResult _ _ s (transition (binaryProgram p q op) A tape t) _
  refine ⟨htail.pc, htail.status, ?_, hready.frame.trans htail.frame⟩
  simpa only [t, hready.left, hready.right] using htail.value

@[expose] def binaryEvaluator (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂)
    (op : NaturalOperation) (hdiv : op ≠ .div) (hmod : op ≠ .mod) :
    Evaluator (fun args => naturalOperation op (v₁ args) (v₂ args))
      (fun args => s₁ args ∧ s₂ args) (fun args => c₁ args + c₂ args + 3) where
  program := binaryProgram p q op
  output := binaryOutput p.program q.program
  outputIndex := rfl
  returnPC := binaryReturn p.program q.program
  returnCode := binaryProgram_code_return p q op
  scalar := binaryProgram_scalar p q op
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs
    exact binaryProgram_evaluate p q op hdiv hmod args hsafe.1 hsafe.2 A tape s hpc hs hargs

#print axioms binaryLeft_return_step
#print axioms binaryRight_return_step
#print axioms binaryChildren_evaluate
#print axioms binaryProgram_evaluate
#print axioms binaryEvaluator
end SchurFormal.NativeControl.Compiler
