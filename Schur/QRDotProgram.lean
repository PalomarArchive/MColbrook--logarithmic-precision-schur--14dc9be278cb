module

public import Schur.MatrixMultiplyLoops
public import Schur.SubroutineFrame

/-! A scalar dot-product wrapper around the checked multiplication body.
It performs no matrix stores and has an independent active return. -/

public section
namespace SchurFormal.QRDotVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000

local instance multiplyLiterals_for_dot : NeZero multiplyProgram.literals :=
  ⟨by change (1 : ℕ) ≠ 0; decide⟩

@[expose] def dotProgram : Program :=
  { multiplyProgram with
    code := fun pc =>
      if 10 ≤ pc.val ∧ pc.val ≤ 33 then multiplyProgram.code pc else
      match pc.val with
      | 0 => .natural 9 0 1
      | 1 => .natural 10 1 2
      | 2 => .natural 11 2 3
      | 3 => .natural 6 0 4
      | 4 => .natural 7 0 5
      | 5 => .naturalArithmetic .add 8 0 9 6
      | 6 => .literal 10 0 7
      | 7 => .literal 11 0 10
      | _ => .halt 0 }

instance dotProgram_reals : NeZero dotProgram.realRegisters :=
  ⟨by change (12 : ℕ) ≠ 0; decide⟩
instance dotProgram_literals : NeZero dotProgram.literals :=
  ⟨by change (1 : ℕ) ≠ 0; decide⟩

@[expose] def dotBodyEmbedding : SubroutineEmbedding multiplyProgram dotProgram where
  reals := Function.Embedding.refl _
  naturals := Function.Embedding.refl _
  labels := Function.Embedding.refl _
  literals := Function.Embedding.refl _
  constants := by intro i; rfl
  active pc := 10 ≤ pc.val ∧ pc.val ≤ 33
  code := by
    intro pc hp
    change (if 10 ≤ pc.val ∧ pc.val ≤ 33 then multiplyProgram.code pc else _) = _
    rw [if_pos hp]
    cases hcode : multiplyProgram.code pc <;> rfl

private theorem dot_linear_pc_step {inputOrder cap b : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (j : Fin 22)
    (hpc : s.pc.val = 11 + j.val) (hs : s.status = .running)
    (hp : s.precision = some b) :
    (transition multiplyProgram A tape s).pc.val = 12 + j.val ∧
    (transition multiplyProgram A tape s).status = .running ∧
    (transition multiplyProgram A tape s).precision = some b := by
  fin_cases j <;> simp [transition, multiplyProgram, hpc, hs, hp]

theorem source_dot_inner_pc {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b m a c i j k : ℕ)
    (h : DotReady s b m a c i j (k+1)) (t : Fin 24) :
    (runFrom multiplyProgram A tape s t.val).pc.val = 10+t.val := by
  have invariant (u : ℕ) (hu : u < 24) :
      (runFrom multiplyProgram A tape s u).pc.val = 10 + u ∧
      (runFrom multiplyProgram A tape s u).status = .running ∧
      (runFrom multiplyProgram A tape s u).precision = some b := by
    induction u with
    | zero => exact ⟨congrArg Fin.val h.pc, h.status, h.precision⟩
    | succ u ih =>
      cases u with
      | zero =>
        simp [runFrom, transition, multiplyProgram, h.pc, h.status,
          h.precision, h.remaining, h.zero]
      | succ v =>
        obtain ⟨hp, hr, hb⟩ := ih (by omega)
        have he := dot_linear_pc_step A tape (runFrom multiplyProgram A tape s (v+1))
          (⟨v, by omega⟩ : Fin 22) (by change _ = 11 + v; omega) hr hb
        exact ⟨he.1.trans (by change 12 + v = 10 + (v + 1 + 1); omega), he.2⟩
  exact (invariant t.val t.isLt).1

theorem source_dot_body_prefix {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b m a c i j k : ℕ)
    (h : DotReady s b m a c i j k) :
    ∀ t < 24*k,
      10 ≤ (runFrom multiplyProgram A tape s t).pc.val ∧
        (runFrom multiplyProgram A tape s t).pc.val ≤ 33 := by
  induction k generalizing s with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht
    by_cases h24 : t < 24
    · have hv := source_dot_inner_pc A tape s b m a c i j k h ⟨t, h24⟩
      change (runFrom multiplyProgram A tape s t).pc.val = 10+t at hv
      constructor <;> omega
    · have hsplit : t = 24+(t-24) := by omega
      rw [hsplit, Operational.runFrom_add, inner_iteration A tape s b m a c i j k h]
      exact ih (innerAfter s b m a c i j k) (innerAfter_ready s b m a c i j k h)
        (t-24) (by omega)

theorem source_dot_full_prefix {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b m a c i j k : ℕ)
    (h : DotReady s b m a c i j k) :
    ∀ t < 24*k+1, dotBodyEmbedding.active (runFrom multiplyProgram A tape s t).pc := by
  intro t ht
  by_cases hlt : t < 24*k
  · exact source_dot_body_prefix A tape s b m a c i j k h t hlt
  · have heq : t = 24*k := by omega
    rw [heq, dot_steps A tape b m a c i j k s h]
    have hr := dotAfter_ready b m a c i j k s h
    change 10 ≤ (dotAfter b m a c i j s k).pc.val ∧
      (dotAfter b m a c i j s k).pc.val ≤ 33
    rw [hr.pc]
    decide

@[expose] noncomputable def dotInitialize (s : MachineState dotProgram) (b : ℕ) :
    MachineState dotProgram :=
  { s with
    pc := 10
    reals := Function.update (Function.update s.reals 10 (roundBits b 0)) 11 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals 9 0) 10 1) 11 2) 6 0) 7 0) 8 (s.naturals 0) }

theorem dot_initialize_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom dotProgram A tape s 8 = dotInitialize s b := by
  apply MultiplyVM.state_ext
  all_goals simp [runFrom, transition, dotProgram, multiplyProgram, hpc, hs, hp,
    dotInitialize, naturalOperation]

end SchurFormal.QRDotVM
