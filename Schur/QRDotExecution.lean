module

public import Schur.QRDotProgram
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRDotVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem source_dotAfter_usedBits (b m a c i j k : ℕ) (s : MachineState multiplyProgram) :
    (dotAfter b m a c i j s k).usedBits = s.usedBits := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [dotAfter, innerAfter] using ih (innerAfter s b m a c i j k)

theorem source_dot_return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b m a c i j k : ℕ)
    (h : DotReady s b m a c i j k) :
    runFrom multiplyProgram A tape s (24*k+1) = exitDotState (dotAfter b m a c i j s k) := by
  rw [Operational.runFrom_add, dot_steps A tape b m a c i j k s h]
  exact dot_exit_steps A tape _ b m a c i j (dotAfter_ready b m a c i j k s h)

theorem dot_initial_source_ready (s : MachineState dotProgram) (b m a c : ℕ)
    (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 0 = m) (ha : s.naturals 3 = a) (hc : s.naturals 4 = c) :
    DotReady (projectState dotBodyEmbedding.toRegisterEmbedding 10 (dotInitialize s b))
      b m a c 0 0 m := by
  constructor <;> simp [projectState, dotBodyEmbedding, dotInitialize,
    dotProgram, multiplyProgram, hs, hp, hm, ha, hc]

theorem dot_evaluate_entry {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b m a c : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 0 = m) (ha : s.naturals 3 = a) (hc : s.naturals 4 = c) :
    let final := runFrom dotProgram A tape s (24*m+9)
    final.pc = 60 ∧ final.status = .running ∧ final.precision = some b ∧
      final.memory = s.memory ∧ final.usedBits = s.usedBits ∧
      (⟨realValue (final.reals 10), realValue (final.reals 11)⟩ : ℂ) =
        roundedDot b (List.ofFn (fun l : Fin m =>
          (memoryComplex s.memory a m 0 l.val, memoryComplex s.memory c m l.val 0))) := by
  let p := dotInitialize s b
  let u := projectState dotBodyEmbedding.toRegisterEmbedding 10 p
  have hr : DotReady u b m a c 0 0 m := dot_initial_source_ready s b m a c hs hp hm ha hc
  have hrel : StateRelation dotBodyEmbedding.toRegisterEmbedding u p :=
    projectState_relation _ 10 p rfl
  have hsim := runFrom_subroutine dotBodyEmbedding A tape u p hrel (24*m+1)
    (fun t ht _ => source_dot_full_prefix A tape u b m a c 0 0 m hr t ht)
  have hret := source_dot_return_steps A tape u b m a c 0 0 m hr
  have hd := dotAfter_ready b m a c 0 0 m u hr
  have srcpc : (runFrom multiplyProgram A tape u (24*m+1)).pc = 60 := by
    rw [hret]
    rfl
  have srcs : (runFrom multiplyProgram A tape u (24*m+1)).status = .running := by
    rw [hret]
    exact hd.status
  have srcp : (runFrom multiplyProgram A tape u (24*m+1)).precision = some b := by
    rw [hret]
    exact hd.precision
  have srcm : (runFrom multiplyProgram A tape u (24*m+1)).memory = s.memory := by
    rw [hret]
    exact dotAfter_memory b m a c 0 0 m u
  have srcb : (runFrom multiplyProgram A tape u (24*m+1)).usedBits = s.usedBits := by
    rw [hret]
    exact source_dotAfter_usedBits b m a c 0 0 m u
  have hz : accumulator u = 0 := by
    have hzero : realValue (roundBits b 0) = 0 := by
      simp [roundBits, realValue, floatZero]
    change (⟨realValue (roundBits b 0), realValue (roundBits b 0)⟩ : ℂ) = 0
    apply Complex.ext <;> exact hzero
  have hv : accumulator (runFrom multiplyProgram A tape u (24*m+1)) =
      roundedDot b (List.ofFn (fun l : Fin m =>
        (memoryComplex s.memory a m 0 l.val, memoryComplex s.memory c m l.val 0))) := by
    rw [hret]
    have hv := dotAfter_accumulator b m a c 0 0 m u
    rw [hz, foldEntries_zero_eq_roundedDot] at hv
    exact hv
  have value : (⟨realValue ((runFrom dotProgram A tape p (24*m+1)).reals 10),
      realValue ((runFrom dotProgram A tape p (24*m+1)).reals 11)⟩ : ℂ) =
      roundedDot b (List.ofFn (fun l : Fin m =>
        (memoryComplex s.memory a m 0 l.val, memoryComplex s.memory c m l.val 0))) := by
    apply Complex.ext
    · exact (congrArg realValue (hsim.2.1 10)).trans (congrArg Complex.re hv)
    · exact (congrArg realValue (hsim.2.1 11)).trans (congrArg Complex.im hv)
  change (runFrom dotProgram A tape s (24*m+9)).pc = 60 ∧ _
  rw [show 24*m+9 = 8+(24*m+1) by omega, Operational.runFrom_add,
    dot_initialize_steps A tape s b hpc hs hp]
  exact ⟨hsim.1.trans (congrArg dotBodyEmbedding.labels srcpc),
    hsim.2.2.2.2.2.2.trans srcs, hsim.2.2.2.2.1.trans srcp,
    hsim.2.2.2.1.trans srcm, hsim.2.2.2.2.2.1.trans srcb, value⟩

theorem dot_entry_active {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b m a c : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 0 = m) (ha : s.naturals 3 = a) (hc : s.naturals 4 = c) :
    ∀ i < 24*m+9, (runFrom dotProgram A tape s i).pc ≠ 60 := by
  have he := dot_evaluate_entry A tape s b m a c hpc hs hp hm ha hc
  have hcode : dotProgram.code 60 = .halt 0 := rfl
  exact runFrom_prefix_avoids_halt A tape s (24*m+9) he.2.1 60 0 hcode

theorem dotProgram_inputFree : InputFree dotProgram := by
  intro pc
  fin_cases pc <;> trivial

theorem dot_steps_bound (m : ℕ) : 24*m+9 ≤ 33*(m+1) := by omega

end SchurFormal.QRDotVM
