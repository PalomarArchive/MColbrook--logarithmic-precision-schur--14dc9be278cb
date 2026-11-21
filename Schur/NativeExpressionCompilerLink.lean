module
public import Schur.NativeExpressionCompilerCall

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem blockBody_scalar {shape : ProgramShape} (b : FiniteBlock shape)
    (hpure : ∀ pc, ScalarOnly (b.source.code pc))
    (pc : Fin (b.source.extraLabels + 1)) : ScalarOnly (blockBody b pc) := by
  unfold blockBody
  split
  · trivial
  · exact scalarOnly_rename b.reals b.naturals b.labels b.literals _ (hpure pc)

theorem linkedCode_scalar {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels + 1) → ShapeCode shape)
    (blocks : List (FiniteBlock shape))
    (hfallback : ∀ pc, ScalarOnly (fallback pc))
    (hpure : ∀ b ∈ blocks, ∀ pc, ScalarOnly (b.source.code pc))
    (pc : Fin (shape.extraLabels + 1)) :
    ScalarOnly (linkedCode (s := shape) fallback blocks pc) := by
  induction blocks with
  | nil => exact hfallback pc
  | cons b bs ih =>
    have hb := hpure b (by simp)
    have hbs : ∀ c ∈ bs, ∀ pc, ScalarOnly (c.source.code pc) :=
      fun c hc => hpure c (by simp [hc])
    cases hi : inverseLabel b.labels pc with
    | none =>
      simpa only [linkedCode, blockCodeAt, hi, Option.map_none, Option.getD_none] using ih hbs
    | some j =>
      simpa only [linkedCode, blockCodeAt, hi, Option.map_some, Option.getD_some] using
        blockBody_scalar b hb j

theorem linkedCode_fallback {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels + 1) → ShapeCode shape)
    (blocks : List (FiniteBlock shape)) (pc : Fin (shape.extraLabels + 1))
    (hout : ∀ b ∈ blocks, ∀ i, b.labels i ≠ pc) :
    linkedCode (s := shape) fallback blocks pc = fallback pc := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb := blockCodeAt_none b pc (hout b (by simp))
    simp only [linkedCode, hb, Option.getD_none]
    exact ih (fun c hc => hout c (by simp [hc]))

theorem naturalArithmetic_result {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (hs : s.status = .running)
    (op : NaturalOperation) (dst x y : Fin (P.extraNaturals + 3))
    (next : Fin (P.extraLabels + 1)) (hdst : 3 ≤ dst.val)
    (hcode : P.code s.pc = .naturalArithmetic op dst x y next)
    (hdiv : (op = .div ∨ op = .mod) → s.naturals y ≠ 0) :
    EvaluationResult dst next s (transition P A tape s)
      (naturalOperation op (s.naturals x) (s.naturals y)) := by
  have hnofault : ¬ ((op = .div ∨ op = .mod) ∧ s.naturals y = 0) :=
    fun h => hdiv h.1 h.2
  constructor
  · simp [transition, hs, hcode, hnofault]
  · simp [transition, hs, hcode, hnofault]
  · simp [transition, hs, hcode, hnofault]
  · constructor
    · simp [transition, hs, hcode, hnofault]
    · simp [transition, hs, hcode, hnofault]
    · simp [transition, hs, hcode, hnofault]
    · simp [transition, hs, hcode, hnofault]
    · intro i
      have hi : inputRegister P i ≠ dst := by
        intro heq
        have hv := congrArg Fin.val heq
        change i.val = dst.val at hv
        omega
      simp [transition, hs, hcode, hi, hnofault]

theorem naturalLiteral_result {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (hs : s.status = .running)
    (dst : Fin (P.extraNaturals + 3)) (k : ℕ)
    (next : Fin (P.extraLabels + 1)) (hdst : 3 ≤ dst.val)
    (hcode : P.code s.pc = .natural dst k next) :
    EvaluationResult dst next s (transition P A tape s) k := by
  constructor
  · simp [transition, hs, hcode]
  · simp [transition, hs, hcode]
  · simp [transition, hs, hcode]
  · constructor
    · simp [transition, hs, hcode]
    · simp [transition, hs, hcode]
    · simp [transition, hs, hcode]
    · simp [transition, hs, hcode]
    · intro i
      have hi : inputRegister P i ≠ dst := by
        intro heq
        have hv := congrArg Fin.val heq
        change i.val = dst.val at hv
        omega
      simp [transition, hs, hcode, hi]

#print axioms blockBody_scalar
#print axioms linkedCode_scalar
#print axioms linkedCode_fallback
#print axioms naturalArithmetic_result
#print axioms naturalLiteral_result
end SchurFormal.NativeControl.Compiler
