module

public import Schur.ScalarExecutionFrame

/-! Scalar subroutine calls with source execution, metadata and caller frames. -/

public section
namespace SchurFormal.Operational
set_option autoImplicit false

theorem scalar_subroutine_call {P Q : Program} (e : SubroutineEmbedding P Q)
    (ret : Fin (P.extraLabels + 1)) (base : Fin (P.extraNaturals + 3))
    (hhalt : P.code ret = .halt base)
    (hactive : ∀ pc, pc ≠ ret → e.active pc)
    (hpure : ∀ pc, ScalarOnly (P.code pc))
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps : ℕ)
    (hpc : s.pc = e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      (runFrom P A tape u steps).pc = ret ∧
        (runFrom P A tape u steps).status = .running) :
    let u := projectState e.toRegisterEmbedding 0 s
    let src := runFrom P A tape u steps
    let dst := runFrom Q A tape s steps
    dst.pc = e.labels ret ∧ dst.status = .running ∧
      dst.memory = s.memory ∧ dst.precision = s.precision ∧
      dst.usedBits = s.usedBits ∧
      (∀ i, dst.reals (e.reals i) = src.reals i) ∧
      (∀ i, dst.naturals (e.naturals i) = src.naturals i) ∧
      (∀ r, (∀ i, e.reals i ≠ r) → dst.reals r = s.reals r) ∧
      (∀ r, (∀ i, e.naturals i ≠ r) → dst.naturals r = s.naturals r) := by
  let u := projectState e.toRegisterEmbedding 0 s
  have hrel : StateRelation e.toRegisterEmbedding u s :=
    projectState_relation e.toRegisterEmbedding 0 s hpc
  have ha : ∀ i < steps, e.active (runFrom P A tape u i).pc := by
    intro i hi
    exact hactive _ (runFrom_prefix_avoids_halt A tape u steps
      hfinish.2 ret base hhalt i hi)
  have he := runFrom_subroutine e A tape u s hrel steps (fun i hi _ => ha i hi)
  have hf := runFrom_scalar_metadata A tape u steps (fun i _ => hpure _)
  exact ⟨he.1.trans (congrArg e.labels hfinish.1),
    he.2.2.2.2.2.2.trans hfinish.2, he.2.2.2.1.trans hf.1,
    he.2.2.2.2.1.trans hf.2.1, he.2.2.2.2.2.1.trans hf.2.2,
    he.2.1, he.2.2.1,
    fun r hr => subroutine_real_frame e A tape u s hrel steps ha r hr,
    fun r hr => subroutine_natural_frame e A tape u s hrel steps ha r hr⟩

end SchurFormal.Operational
