module

public import Schur.FiniteBlockLinker

/-! Prefix execution and the patched return step of the concrete finite
block linker. Source states are projected from the actual caller state. -/

public section
namespace SchurFormal.Operational

set_option autoImplicit false

@[expose] def projectState {P Q : Program} (e : RegisterEmbedding P Q)
    (pc : Fin (P.extraLabels + 1)) (t : MachineState Q) : MachineState P where
  pc := pc
  reals := fun i => t.reals (e.reals i)
  naturals := fun i => t.naturals (e.naturals i)
  memory := t.memory
  precision := t.precision
  usedBits := t.usedBits
  status := t.status

theorem projectState_relation {P Q : Program} (e : RegisterEmbedding P Q)
    (pc : Fin (P.extraLabels + 1)) (t : MachineState Q)
    (hpc : t.pc = e.labels pc) :
    StateRelation e (projectState e pc t) t :=
  ⟨hpc, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem finiteBlock_run_prefix {shape : ProgramShape}
    (constants : Fin shape.literals → ℚ)
    (fallback : Fin (shape.extraLabels + 1) → ShapeCode shape)
    (before after : List (FiniteBlock shape)) (b : FiniteBlock shape)
    (hconstants : ∀ i, constants (b.literals i) = b.source.constants i)
    (hdisjoint : ∀ c ∈ before, ∀ i j, c.labels i ≠ b.labels j)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (pc : Fin (b.source.extraLabels + 1))
    (t : MachineState (linkedProgram shape constants fallback (before ++ b :: after)))
    (hpc : t.pc = b.labels pc) (steps : ℕ)
    (hactive : ∀ i < steps,
      (runFrom b.source A tape
        (projectState (finiteBlockEmbedding constants fallback before after b
          hconstants hdisjoint).toRegisterEmbedding pc t) i).pc ≠ b.returnLabel) :
    let e := finiteBlockEmbedding constants fallback before after b hconstants hdisjoint
    StateRelation e.toRegisterEmbedding
      (runFrom b.source A tape (projectState e.toRegisterEmbedding pc t) steps)
      (runFrom _ A tape t steps) := by
  dsimp only
  apply runFrom_subroutine
  · exact projectState_relation _ pc t hpc
  · intro i hi _
    exact hactive i hi

theorem finiteBlock_return_step {shape : ProgramShape}
    (constants : Fin shape.literals → ℚ)
    (fallback : Fin (shape.extraLabels + 1) → ShapeCode shape)
    (before after : List (FiniteBlock shape)) (b : FiniteBlock shape)
    (hdisjoint : ∀ c ∈ before, ∀ i j, c.labels i ≠ b.labels j)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (t : MachineState (linkedProgram shape constants fallback (before ++ b :: after)))
    (hpc : t.pc = b.labels b.returnLabel) (hs : t.status = .running) :
    transition _ A tape t = { t with pc := b.continuation } := by
  have hc := linkedCode_return fallback before after b hdisjoint
  simp only [transition, hs, linkedProgram, hpc, hc]

theorem finiteBlock_return_data {shape : ProgramShape}
    (constants : Fin shape.literals → ℚ)
    (fallback : Fin (shape.extraLabels + 1) → ShapeCode shape)
    (before after : List (FiniteBlock shape)) (b : FiniteBlock shape)
    (hdisjoint : ∀ c ∈ before, ∀ i j, c.labels i ≠ b.labels j)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (t : MachineState (linkedProgram shape constants fallback (before ++ b :: after)))
    (hpc : t.pc = b.labels b.returnLabel) (hs : t.status = .running) :
    let next := transition _ A tape t
    next.pc = b.continuation ∧ next.reals = t.reals ∧
      next.naturals = t.naturals ∧ next.memory = t.memory ∧
      next.precision = t.precision ∧ next.usedBits = t.usedBits ∧
      next.status = .running := by
  rw [finiteBlock_return_step constants fallback before after b hdisjoint A tape t hpc hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs⟩

end SchurFormal.Operational
