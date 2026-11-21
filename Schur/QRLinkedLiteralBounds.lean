module
public import Schur.FiniteBlockLinker
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem renameInstruction_natural_literal_bound {R N L K R' N' L' K' : ℕ}
    (r : Fin R ↪ Fin R') (v : Fin N ↪ Fin N') (l : Fin L ↪ Fin L') (c : Fin K ↪ Fin K')
    (code : Instruction R N L K) (M : ℕ)
    (h : ∀ dst k next,code=.natural dst k next → k≤M) :
    ∀ dst k next,renameInstruction r v l c code=.natural dst k next → k≤M := by
  intro dst k next hc
  cases code <;> simp only [renameInstruction] at hc <;> cases hc
  exact h _ _ _ rfl

theorem blockBody_natural_literal_bound {s : ProgramShape} (b : FiniteBlock s) (M : ℕ)
    (h : NativeLiteralBound b.source M) (pc : Fin (b.source.extraLabels+1)) :
    ∀ dst k next,blockBody b pc=.natural dst k next → k≤M := by
  intro dst k next hc
  unfold blockBody at hc
  split at hc
  · cases hc
  · exact renameInstruction_natural_literal_bound b.reals b.naturals b.labels b.literals
      (b.source.code pc) M (h pc) dst k next hc

theorem blockCodeAt_natural_literal_bound {s : ProgramShape} (b : FiniteBlock s) (M : ℕ)
    (h : NativeLiteralBound b.source M) (pc : Fin (s.extraLabels+1)) :
    ∀ dst k next,blockCodeAt b pc=some (.natural dst k next) → k≤M := by
  intro dst k next hc
  cases hi : inverseLabel b.labels pc with
  | none =>
    simp only [blockCodeAt,hi,Option.map_none] at hc
    cases hc
  | some src =>
    have hb : blockBody b src=.natural dst k next := by
      simpa only [blockCodeAt,hi,Option.map_some,Option.some.injEq] using hc
    exact blockBody_natural_literal_bound b M h src dst k next hb

theorem linkedCode_natural_literal_bound {s : ProgramShape}
    (fallback : Fin (s.extraLabels+1)→ShapeCode s) (blocks : List (FiniteBlock s)) (M : ℕ)
    (hf : ∀ pc dst k next,fallback pc=.natural dst k next → k≤M)
    (hb : ∀ b∈blocks,NativeLiteralBound b.source M) :
    ∀ pc dst k next,linkedCode fallback blocks pc=.natural dst k next → k≤M := by
  induction blocks with
  | nil => exact hf
  | cons b bs ih =>
    intro pc dst k next hc
    cases hi : blockCodeAt b pc with
    | none =>
      exact ih (fun q hq => hb q (by simp [hq])) pc dst k next
        (by simpa only [linkedCode,hi,Option.getD_none] using hc)
    | some code =>
      have he : code=.natural dst k next := by
        simpa only [linkedCode,hi,Option.getD_some] using hc
      rw [he] at hi
      exact blockCodeAt_natural_literal_bound b M (hb b (by simp)) pc dst k next hi

theorem linkedProgram_natural_literal_bound (s : ProgramShape) (constants : Fin s.literals→ℚ)
    (fallback : Fin (s.extraLabels+1)→ShapeCode s) (blocks : List (FiniteBlock s)) (M : ℕ)
    (hf : ∀ pc dst k next,fallback pc=.natural dst k next → k≤M)
    (hb : ∀ b∈blocks,NativeLiteralBound b.source M) :
    NativeLiteralBound (linkedProgram s constants fallback blocks) M :=
  linkedCode_natural_literal_bound fallback blocks M hf hb

end SchurFormal.Operational
