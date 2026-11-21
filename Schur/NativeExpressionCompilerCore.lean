module
public import Schur.NativeExpression
public import Schur.FiniteBlockExecution
public import Schur.ScalarSubroutineCall

/-! Fixed finite natural evaluators. Inputs0..2 remain the original n,kd,kp.
Private scratch banks are statically allocated before any input is supplied. -/

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] def inputRegister (P : Program) (i : Fin 3) : Fin (P.extraNaturals + 3) :=
  ⟨i.val, by omega⟩

structure NaturalFrame {P : Program} (s t : MachineState P) : Prop where
  reals : t.reals = s.reals
  memory : t.memory = s.memory
  precision : t.precision = s.precision
  usedBits : t.usedBits = s.usedBits
  inputs : ∀ i : Fin 3, t.naturals (inputRegister P i) = s.naturals (inputRegister P i)

theorem NaturalFrame.refl {P : Program} (s : MachineState P) : NaturalFrame s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem NaturalFrame.trans {P : Program} {s t u : MachineState P}
    (hst : NaturalFrame s t) (htu : NaturalFrame t u) : NaturalFrame s u :=
  ⟨htu.reals.trans hst.reals, htu.memory.trans hst.memory,
    htu.precision.trans hst.precision, htu.usedBits.trans hst.usedBits,
    fun i => (htu.inputs i).trans (hst.inputs i)⟩

structure EvaluationResult {P : Program}
    (out : Fin (P.extraNaturals + 3)) (ret : Fin (P.extraLabels + 1))
    (s t : MachineState P) (value : ℕ) : Prop where
  pc : t.pc = ret
  status : t.status = .running
  value : t.naturals out = value
  frame : NaturalFrame s t

structure Evaluator (value : (Fin 3 → ℕ) → ℕ)
    (safe : (Fin 3 → ℕ) → Prop) (bound : (Fin 3 → ℕ) → ℕ) where
  program : Program
  output : Fin (program.extraNaturals + 3)
  outputIndex : output.val = 3
  returnPC : Fin (program.extraLabels + 1)
  returnCode : program.code returnPC = .halt output
  scalar : ∀ pc, ScalarOnly (program.code pc)
  correct : ∀ (args : Fin 3 → ℕ), safe args →
    ∀ {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
      (s : MachineState program),
      s.pc = 0 → s.status = .running →
      (∀ i : Fin 3, s.naturals (inputRegister program i) = args i) →
      ∃ steps : ℕ, steps ≤ bound args ∧
        EvaluationResult output returnPC s (runFrom program A tape s steps) (value args)

@[expose] def naturalBank {a b : ℕ} (start : ℕ)
    (hstart : 3 ≤ start) (hfit : start + a ≤ b + 3) :
    Fin (a + 3) ↪ Fin (b + 3) where
  toFun i := ⟨if i.val < 3 then i.val else start + (i.val - 3), by
    split_ifs <;> omega⟩
  inj' := by
    intro i j hij
    have heq := congrArg Fin.val hij
    dsimp at heq
    split_ifs at heq <;> apply Fin.ext <;> omega

theorem naturalBank_input {a b : ℕ} (start : ℕ)
    (hstart : 3 ≤ start) (hfit : start + a ≤ b + 3) (i : Fin 3) :
    naturalBank (a := a) (b := b) start hstart hfit ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ := by
  apply Fin.ext
  simp [naturalBank, i.isLt]

theorem naturalBank_extra_val {a b : ℕ} (start : ℕ)
    (hstart : 3 ≤ start) (hfit : start + a ≤ b + 3)
    (i : Fin (a + 3)) (hi : 3 ≤ i.val) :
    (naturalBank (a := a) (b := b) start hstart hfit i).val = start + (i.val - 3) := by
  simp [naturalBank, not_lt.mpr hi]

theorem naturalBank_avoids {a b : ℕ} (start : ℕ)
    (hstart : 3 ≤ start) (hfit : start + a ≤ b + 3)
    (r : Fin (b + 3)) (hr : 3 ≤ r.val)
    (hout : r.val < start ∨ start + a ≤ r.val) :
    ∀ i, naturalBank (a := a) (b := b) start hstart hfit i ≠ r := by
  intro i heq
  have hv := congrArg Fin.val heq
  dsimp [naturalBank] at hv
  split_ifs at hv <;> omega

theorem scalarOnly_rename {R N L K R' N' L' K' : ℕ}
    (reals : Fin R ↪ Fin R') (naturals : Fin N ↪ Fin N')
    (labels : Fin L ↪ Fin L') (literals : Fin K ↪ Fin K')
    (i : Instruction R N L K) (hi : ScalarOnly i) :
    ScalarOnly (renameInstruction reals naturals labels literals i) := by
  cases i <;> simp_all [ScalarOnly, renameInstruction]

@[expose] def literalProgram (k : ℕ) : Program where
  extraLabels := 1
  realRegisters := 0
  extraNaturals := 1
  literals := 0
  constants := Fin.elim0
  code pc := if pc.val = 0 then .natural 3 k 1 else .halt 3

theorem literalProgram_evaluate (k : ℕ) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (literalProgram k)) (hpc : s.pc = 0)
    (hs : s.status = .running) :
    EvaluationResult 3 1 s (runFrom (literalProgram k) A tape s 1) k := by
  constructor
  · simp [runFrom, transition, literalProgram, hpc, hs]
  · simp [runFrom, transition, literalProgram, hpc, hs]
  · simp [runFrom, transition, literalProgram, hpc, hs]
  · constructor
    · simp [runFrom, transition, literalProgram, hpc, hs]
    · simp [runFrom, transition, literalProgram, hpc, hs]
    · simp [runFrom, transition, literalProgram, hpc, hs]
    · simp [runFrom, transition, literalProgram, hpc, hs]
    · intro i
      fin_cases i <;> simp [runFrom, transition, literalProgram, inputRegister, hpc, hs]

@[expose] def literalEvaluator (k : ℕ) :
    Evaluator (fun _ => k) (fun _ => True) (fun _ => 1) where
  program := literalProgram k
  output := 3
  outputIndex := rfl
  returnPC := 1
  returnCode := rfl
  scalar := by intro pc; simp only [literalProgram]; split <;> trivial
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs
    exact ⟨1, le_rfl, literalProgram_evaluate k A tape s hpc hs⟩

@[expose] def inputProgram (i : Fin 3) : Program where
  extraLabels := 2
  realRegisters := 0
  extraNaturals := 2
  literals := 0
  constants := Fin.elim0
  code pc := match pc.val with
    | 0 => .natural 4 0 1
    | 1 => .naturalArithmetic .add 3 ⟨i.val, by omega⟩ 4 2
    | _ => .halt 3

theorem inputProgram_evaluate (i : Fin 3) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (inputProgram i)) (hpc : s.pc = 0)
    (hs : s.status = .running) :
    EvaluationResult 3 2 s (runFrom (inputProgram i) A tape s 2)
      (s.naturals (inputRegister (inputProgram i) i)) := by
  have hi : i.val ≠ 4 := by omega
  have hi4 : (⟨i.val, by omega⟩ : Fin 5) ≠ 4 := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = 4 at hv
    omega
  constructor
  · simp [runFrom, transition, inputProgram, hpc, hs]
  · simp [runFrom, transition, inputProgram, hpc, hs]
  · simp [runFrom, transition, inputProgram, hpc, hs, inputRegister, naturalOperation, hi4]
  · constructor
    · simp [runFrom, transition, inputProgram, hpc, hs]
    · simp [runFrom, transition, inputProgram, hpc, hs]
    · simp [runFrom, transition, inputProgram, hpc, hs]
    · simp [runFrom, transition, inputProgram, hpc, hs]
    · intro j
      fin_cases j <;> simp [runFrom, transition, inputProgram, inputRegister, hpc, hs]

@[expose] def inputEvaluator (i : Fin 3) :
    Evaluator (fun args => args i) (fun _ => True) (fun _ => 2) where
  program := inputProgram i
  output := 3
  outputIndex := rfl
  returnPC := 2
  returnCode := rfl
  scalar := by intro pc; simp only [inputProgram]; split <;> trivial
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs
    refine ⟨2, le_rfl, ?_⟩
    simpa only [hargs] using inputProgram_evaluate i A tape s hpc hs

#print axioms NaturalFrame.refl
#print axioms NaturalFrame.trans
#print axioms naturalBank_input
#print axioms naturalBank_extra_val
#print axioms naturalBank_avoids
#print axioms scalarOnly_rename
#print axioms literalProgram_evaluate
#print axioms inputProgram_evaluate
#print axioms literalEvaluator
#print axioms inputEvaluator
end SchurFormal.NativeControl.Compiler
