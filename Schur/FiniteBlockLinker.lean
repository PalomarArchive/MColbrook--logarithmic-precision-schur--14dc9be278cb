module

public import Schur.ExecutionComposition
public import Mathlib.Tactic

/-! Finite block linking by constant label lookup. Only a block's proved
return halt is patched, to a fixed continuation jump. No runtime call,
index oracle, natural heap or extra machine instruction is introduced. -/

public section
namespace SchurFormal.Operational

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def inverseLabel {a b : ℕ} (e : Fin a ↪ Fin b) (pc : Fin b) : Option (Fin a) :=
  if h : ∃ i, e i = pc then
    some ((Finset.univ.filter (fun i => e i = pc)).min' (by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, by simp [hi]⟩))
  else none

theorem inverseLabel_self {a b : ℕ} (e : Fin a ↪ Fin b) (i : Fin a) :
    inverseLabel e (e i) = some i := by
  have he : ∃ j, e j = e i := ⟨i, rfl⟩
  simp only [inverseLabel, dite_eq_left he]
  congr 1
  apply e.injective
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j : Fin a => e j = e i)) _)).2

theorem inverseLabel_none {a b : ℕ} (e : Fin a ↪ Fin b) (pc : Fin b)
    (h : ∀ i, e i ≠ pc) : inverseLabel e pc = none := by
  have hn : ¬ ∃ i, e i = pc := by rintro ⟨i, hi⟩; exact h i hi
  simp [inverseLabel, hn]

structure ProgramShape where
  realRegisters : ℕ
  extraNaturals : ℕ
  extraLabels : ℕ
  literals : ℕ

abbrev ShapeCode (s : ProgramShape) :=
  Instruction s.realRegisters (s.extraNaturals + 3) (s.extraLabels + 1) s.literals

structure FiniteBlock (s : ProgramShape) where
  source : Program
  reals : Fin source.realRegisters ↪ Fin s.realRegisters
  naturals : Fin (source.extraNaturals + 3) ↪ Fin (s.extraNaturals + 3)
  labels : Fin (source.extraLabels + 1) ↪ Fin (s.extraLabels + 1)
  literals : Fin source.literals ↪ Fin s.literals
  returnLabel : Fin (source.extraLabels + 1)
  returnBase : Fin (source.extraNaturals + 3)
  returnCode : source.code returnLabel = .halt returnBase
  continuation : Fin (s.extraLabels + 1)

@[expose] def blockBody {s : ProgramShape} (b : FiniteBlock s)
    (pc : Fin (b.source.extraLabels + 1)) : ShapeCode s :=
  if pc = b.returnLabel then .jump b.continuation else
    renameInstruction b.reals b.naturals b.labels b.literals (b.source.code pc)

@[expose] def blockCodeAt {s : ProgramShape} (b : FiniteBlock s)
    (pc : Fin (s.extraLabels + 1)) : Option (ShapeCode s) :=
  (inverseLabel b.labels pc).map (blockBody b)

theorem blockCodeAt_self {s : ProgramShape} (b : FiniteBlock s)
    (pc : Fin (b.source.extraLabels + 1)) :
    blockCodeAt b (b.labels pc) = some (blockBody b pc) := by
  simp only [blockCodeAt, inverseLabel_self, Option.map_some]

theorem blockCodeAt_none {s : ProgramShape} (b : FiniteBlock s)
    (pc : Fin (s.extraLabels + 1)) (h : ∀ i, b.labels i ≠ pc) :
    blockCodeAt b pc = none := by
  simp only [blockCodeAt, inverseLabel_none b.labels pc h, Option.map_none]

@[expose] def linkedCode {s : ProgramShape}
    (fallback : Fin (s.extraLabels + 1) → ShapeCode s) :
    List (FiniteBlock s) → Fin (s.extraLabels + 1) → ShapeCode s
  | [], pc => fallback pc
  | b :: bs, pc => (blockCodeAt b pc).getD (linkedCode fallback bs pc)

theorem linkedCode_at {s : ProgramShape}
    (fallback : Fin (s.extraLabels + 1) → ShapeCode s)
    (before after : List (FiniteBlock s)) (b : FiniteBlock s)
    (hdisjoint : ∀ c ∈ before, ∀ i j, c.labels i ≠ b.labels j)
    (pc : Fin (b.source.extraLabels + 1)) :
    linkedCode fallback (before ++ b :: after) (b.labels pc) = blockBody b pc := by
  induction before with
  | nil => simp only [List.nil_append, linkedCode, blockCodeAt_self, Option.getD_some]
  | cons c cs ih =>
    have hn := blockCodeAt_none c (b.labels pc)
      (fun i => hdisjoint c (by simp) i pc)
    simp only [List.cons_append, linkedCode, hn, Option.getD_none]
    exact ih (fun d hd i j => hdisjoint d (by simp [hd]) i j)

@[expose] def linkedProgram (s : ProgramShape) (constants : Fin s.literals → ℚ)
    (fallback : Fin (s.extraLabels + 1) → ShapeCode s) (blocks : List (FiniteBlock s)) : Program where
  extraLabels := s.extraLabels
  realRegisters := s.realRegisters
  extraNaturals := s.extraNaturals
  literals := s.literals
  constants := constants
  code := linkedCode fallback blocks

@[expose] def finiteBlockEmbedding {s : ProgramShape} (constants : Fin s.literals → ℚ)
    (fallback : Fin (s.extraLabels + 1) → ShapeCode s)
    (before after : List (FiniteBlock s)) (b : FiniteBlock s)
    (hconstants : ∀ i, constants (b.literals i) = b.source.constants i)
    (hdisjoint : ∀ c ∈ before, ∀ i j, c.labels i ≠ b.labels j) :
    SubroutineEmbedding b.source (linkedProgram s constants fallback (before ++ b :: after)) where
  reals := b.reals
  naturals := b.naturals
  labels := b.labels
  literals := b.literals
  constants := hconstants
  active := fun pc => pc ≠ b.returnLabel
  code := by
    intro pc hp
    change linkedCode fallback (before ++ b :: after) (b.labels pc) = _
    rw [linkedCode_at fallback before after b hdisjoint pc]
    simp only [blockBody, ite_eq_right hp]

theorem linkedCode_return {s : ProgramShape}
    (fallback : Fin (s.extraLabels + 1) → ShapeCode s)
    (before after : List (FiniteBlock s)) (b : FiniteBlock s)
    (hdisjoint : ∀ c ∈ before, ∀ i j, c.labels i ≠ b.labels j) :
    linkedCode fallback (before ++ b :: after) (b.labels b.returnLabel) = .jump b.continuation := by
  rw [linkedCode_at fallback before after b hdisjoint b.returnLabel]
  simp [blockBody]

@[expose] def labelOffset {a L : ℕ} (start : ℕ) (h : start + a ≤ L) : Fin a ↪ Fin L where
  toFun i := ⟨start + i.val, by omega⟩
  inj' := by intro i j hij; apply Fin.ext; have hv := congrArg Fin.val hij; dsimp at hv; omega

theorem labelOffset_ne {a b L : ℕ} (sa sb : ℕ) (ha : sa + a ≤ L) (hb : sb + b ≤ L)
    (hab : sa + a ≤ sb) (i : Fin a) (j : Fin b) :
    labelOffset sa ha i ≠ labelOffset sb hb j := by
  intro h
  have hv := congrArg Fin.val h
  change sa + i.val = sb + j.val at hv
  omega

end SchurFormal.Operational
