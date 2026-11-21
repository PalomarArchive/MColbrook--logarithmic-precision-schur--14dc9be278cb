module
public import Schur.NativeExpressionCompilerCore

/-! Framed calls to a compiled natural evaluator. The source bank is projected
from the actual caller state and every executed step is a Model transition. -/

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem Evaluator.extra_pos {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
    {bound : (Fin 3 → ℕ) → ℕ} (e : Evaluator value safe bound) :
    1 ≤ e.program.extraNaturals := by
  have h := e.output.isLt
  rw [e.outputIndex] at h
  omega

@[expose] def emptyEmbedding {a b : ℕ} (ha : a = 0) : Fin a ↪ Fin b where
  toFun i := Fin.elim0 (Fin.cast ha i)
  inj' := by intro i; exact Fin.elim0 (Fin.cast ha i)

@[expose] def Evaluator.weaken {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
    {bound : (Fin 3 → ℕ) → ℕ}
    (e : Evaluator value safe bound)
    (safe' : (Fin 3 → ℕ) → Prop) (bound' : (Fin 3 → ℕ) → ℕ)
    (hsafe : ∀ args, safe' args → safe args)
    (hbound : ∀ args, safe' args → bound args ≤ bound' args) :
    Evaluator value safe' bound' where
  program := e.program
  output := e.output
  outputIndex := e.outputIndex
  returnPC := e.returnPC
  returnCode := e.returnCode
  scalar := e.scalar
  correct := by
    intro args h n cap A tape s hpc hs hargs
    obtain ⟨steps, hsteps, hvalue⟩ := e.correct args (hsafe args h) A tape s hpc hs hargs
    exact ⟨steps, hsteps.trans (hbound args h), hvalue⟩

theorem NaturalFrame.change_pc {P : Program} (s : MachineState P)
    (pc : Fin (P.extraLabels + 1)) : NaturalFrame s {s with pc := pc} :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem evaluator_subroutine_call {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
    {bound : (Fin 3 → ℕ) → ℕ}
    (ev : Evaluator value safe bound) {Q : Program}
    (e : SubroutineEmbedding ev.program Q)
    (hactive : ∀ pc, pc ≠ ev.returnPC → e.active pc)
    (hinputs : ∀ i : Fin 3, e.naturals (inputRegister ev.program i) = inputRegister Q i)
    (args : Fin 3 → ℕ) (hsafe : safe args)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (hpc : s.pc = e.labels 0) (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (inputRegister Q i) = args i) :
    ∃ steps : ℕ, steps ≤ bound args ∧
      EvaluationResult (e.naturals ev.output) (e.labels ev.returnPC)
        s (runFrom Q A tape s steps) (value args) ∧
      ∀ r, (∀ i, e.naturals i ≠ r) →
        (runFrom Q A tape s steps).naturals r = s.naturals r := by
  let u := projectState e.toRegisterEmbedding 0 s
  have huArgs : ∀ i : Fin 3, u.naturals (inputRegister ev.program i) = args i := by
    intro i
    change s.naturals (e.naturals (inputRegister ev.program i)) = args i
    rw [hinputs i]
    exact hargs i
  obtain ⟨steps, hsteps, heval⟩ := ev.correct args hsafe A tape u rfl hs huArgs
  have hcall := scalar_subroutine_call e ev.returnPC ev.output ev.returnCode
    hactive ev.scalar A tape s steps hpc ⟨heval.pc, heval.status⟩
  dsimp only at hcall
  rcases hcall with ⟨hpcDst, hsDst, hmem, hprec, hbits, hreals, hnats, hRframe, hNframe⟩
  refine ⟨steps, hsteps, ⟨hpcDst, hsDst, ?_, ?_⟩, hNframe⟩
  · exact (hnats ev.output).trans heval.value
  · constructor
    · funext r
      by_cases hr : ∃ i, e.reals i = r
      · obtain ⟨i, rfl⟩ := hr
        exact (hreals i).trans (congrFun heval.frame.reals i)
      · exact hRframe r (fun i hi => hr ⟨i, hi⟩)
    · exact hmem
    · exact hprec
    · exact hbits
    · intro i
      calc
        _ = (runFrom Q A tape s steps).naturals (e.naturals (inputRegister ev.program i)) := by
          rw [hinputs i]
        _ = (runFrom ev.program A tape u steps).naturals (inputRegister ev.program i) :=
          hnats _
        _ = u.naturals (inputRegister ev.program i) := heval.frame.inputs i
        _ = s.naturals (inputRegister Q i) := by
          change s.naturals (e.naturals (inputRegister ev.program i)) = _
          rw [hinputs i]

@[expose] def NativeOnly {R N L K : ℕ} (i : Instruction R N L K) : Prop :=
  match i with
  | .natural _ _ _ | .naturalArithmetic _ _ _ _ _ |
      .naturalLess _ _ _ _ | .naturalEqual _ _ _ _ | .jump _ | .halt _ => True
  | _ => False

instance nativeOnly_decidable {R N L K : ℕ} (i : Instruction R N L K) :
    Decidable (NativeOnly i) := by
  cases i <;> simp [NativeOnly] <;> infer_instance

theorem NativeOnly.scalar {R N L K : ℕ} (i : Instruction R N L K)
    (hi : NativeOnly i) : ScalarOnly i := by
  cases i <;> simp_all [NativeOnly, ScalarOnly]

theorem transition_native_reals {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (h : NativeOnly (P.code s.pc)) :
    (transition P A tape s).reals = s.reals := by
  cases hs : s.status <;> cases hc : P.code s.pc <;> simp_all [transition, NativeOnly]
  all_goals split <;> rfl

theorem runFrom_native_reals {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (steps : ℕ)
    (h : ∀ pc, NativeOnly (P.code pc)) :
    (runFrom P A tape s steps).reals = s.reals := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    exact (transition_native_reals A tape (runFrom P A tape s steps) (h _)).trans ih

theorem private_scalar_subroutine_call {P Q : Program}
    (e : SubroutineEmbedding P Q)
    (ret : Fin (P.extraLabels + 1)) (out : Fin (P.extraNaturals + 3))
    (hhalt : P.code ret = .halt out)
    (hactive : ∀ pc, pc ≠ ret → e.active pc)
    (hpure : ∀ pc, NativeOnly (P.code pc))
    (hout : ∀ i : Fin 3, ∀ j, e.naturals j ≠ inputRegister Q i)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps value : ℕ) (hpc : s.pc = e.labels 0)
    (hfinish :
      let src := runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
      src.pc = ret ∧ src.status = .running ∧ src.naturals out = value) :
    EvaluationResult (e.naturals out) (e.labels ret) s (runFrom Q A tape s steps) value ∧
      ∀ r, (∀ i, e.naturals i ≠ r) →
        (runFrom Q A tape s steps).naturals r = s.naturals r := by
  have hcall := scalar_subroutine_call e ret out hhalt hactive (fun pc => NativeOnly.scalar _ (hpure pc)) A tape s steps hpc
    ⟨hfinish.1, hfinish.2.1⟩
  dsimp only at hcall
  rcases hcall with ⟨hpcDst, hsDst, hmem, hprec, hbits, hreals, hnats, hRframe, hNframe⟩
  refine ⟨⟨hpcDst, hsDst, (hnats out).trans hfinish.2.2, ?_⟩, hNframe⟩
  constructor
  · have hsrc := runFrom_native_reals A tape (projectState e.toRegisterEmbedding 0 s) steps hpure
    funext r
    by_cases hr : ∃ i, e.reals i = r
    · obtain ⟨i, rfl⟩ := hr
      exact (hreals i).trans (congrFun hsrc i)
    · exact hRframe r (fun i hi => hr ⟨i, hi⟩)
  · exact hmem
  · exact hprec
  · exact hbits
  · intro i
    exact hNframe (inputRegister Q i) (hout i)

#print axioms Evaluator.extra_pos
#print axioms Evaluator.weaken
#print axioms NaturalFrame.change_pc
#print axioms evaluator_subroutine_call
#print axioms NativeOnly.scalar
#print axioms transition_native_reals
#print axioms runFrom_native_reals
#print axioms private_scalar_subroutine_call
end SchurFormal.NativeControl.Compiler
