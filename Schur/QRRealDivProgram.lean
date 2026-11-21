module

public import Schur.HouseholderNorm
public import Schur.ExecutionComposition
public import Mathlib.Tactic

/-! Two guarded real divisions implement complex division by a real scalar. -/

public section
namespace SchurFormal.QRRealDivVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem roundComplex_div_real_components (b : ℕ) (z : ℂ) (d : ℝ) :
    roundComplex b (z/(d : ℂ)) =
      ⟨qrRoundReal b (z.re/d), qrRoundReal b (z.im/d)⟩ := by
  have hid : d*(d⁻¹*d⁻¹) = d⁻¹ := by
    by_cases hd : d = 0
    · simp [hd]
    · simp [← mul_assoc, hd]
  apply Complex.ext <;> simp [roundComplex, qrRoundReal, div_eq_mul_inv, hid]

@[expose] def realDivProgram : Program where
  extraLabels := 7
  realRegisters := 6
  extraNaturals := 1
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 3 0 1
    | 1 => .literal 3 0 2
    | 2 => .equal 2 3 6 3
    | 3 => .arithmetic .div 4 0 2 4
    | 4 => .arithmetic .div 5 1 2 7
    | 6 => .natural 3 1 7
    | _ => .halt 0

instance realDivProgram_reals : NeZero realDivProgram.realRegisters := ⟨by decide⟩
instance realDivProgram_literals : NeZero realDivProgram.literals := ⟨by decide⟩

theorem realDiv_state_ext {s t : MachineState realDivProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def realDivSuccess (s : MachineState realDivProgram) (b : ℕ) :
    MachineState realDivProgram :=
  { s with
    pc := 7
    reals := Function.update (Function.update (Function.update s.reals 3 (roundBits b 0))
      4 (roundBits b (realValue (s.reals 0)/realValue (s.reals 2))))
      5 (roundBits b (realValue (s.reals 1)/realValue (s.reals 2)))
    naturals := Function.update s.naturals 3 0 }

@[expose] noncomputable def realDivRejected (s : MachineState realDivProgram) (b : ℕ) :
    MachineState realDivProgram :=
  { s with
    pc := 7
    reals := Function.update s.reals 3 (roundBits b 0)
    naturals := Function.update s.naturals 3 1 }

theorem realDiv_success_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState realDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : realValue (s.reals 2) ≠ 0) :
    runFrom realDivProgram A tape s 5 = realDivSuccess s b := by
  have hz : realValue (roundBits b 0) = 0 := by simp [roundBits, realValue, floatZero]
  apply realDiv_state_ext
  all_goals simp [runFrom, transition, realDivProgram, hpc, hs, hp, hd, hz,
    realDivSuccess, realOperation]

theorem realDiv_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState realDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : realValue (s.reals 2) = 0) :
    runFrom realDivProgram A tape s 4 = realDivRejected s b := by
  have hz : realValue (roundBits b 0) = 0 := by simp [roundBits, realValue, floatZero]
  apply realDiv_state_ext
  all_goals simp [runFrom, transition, realDivProgram, hpc, hs, hp, hd, hz, realDivRejected]

theorem realDiv_success_value (s : MachineState realDivProgram) (b : ℕ) :
    (⟨realValue ((realDivSuccess s b).reals 4),
      realValue ((realDivSuccess s b).reals 5)⟩ : ℂ) =
      roundComplex b ((⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)/
        (realValue (s.reals 2) : ℂ)) := by
  rw [roundComplex_div_real_components]
  rfl

theorem realDiv_success_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState realDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : realValue (s.reals 2) ≠ 0) :
    ∀ i < 5, (runFrom realDivProgram A tape s i).pc ≠ 7 := by
  have hr := realDiv_success_steps A tape s b hpc hs hp hd
  have hrun : (runFrom realDivProgram A tape s 5).status = .running := by rw [hr]; exact hs
  exact runFrom_prefix_avoids_halt A tape s 5 hrun 7 0 rfl

theorem realDiv_rejected_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState realDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : realValue (s.reals 2) = 0) :
    ∀ i < 4, (runFrom realDivProgram A tape s i).pc ≠ 7 := by
  have hr := realDiv_rejected_steps A tape s b hpc hs hp hd
  have hrun : (runFrom realDivProgram A tape s 4).status = .running := by rw [hr]; exact hs
  exact runFrom_prefix_avoids_halt A tape s 4 hrun 7 0 rfl

end SchurFormal.QRRealDivVM
