module

public import Schur.InverseKernelScalar
public import Schur.QRRealDivProgram
public import Schur.ExecutionComposition
public import Schur.InputIrrelevance
public import Mathlib.Tactic

/-! The actual guarded four-product complex division for triangular solves. -/

public section
namespace SchurFormal.InverseDivVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem inverseNumerator_components (b : ℕ) (z w : ℂ) :
    inverseNumerator b z w =
      ⟨qrRoundReal b (qrRoundReal b (w.re*z.re)+qrRoundReal b (w.im*z.im)),
        qrRoundReal b (qrRoundReal b (w.re*z.im)-qrRoundReal b (w.im*z.re))⟩ := by
  apply Complex.ext <;> simp [inverseNumerator, roundComplex, qrRoundReal]

@[expose] def complexDivProgram : Program where
  extraLabels := 21
  realRegisters := 16
  extraNaturals := 1
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 3 0 1
    | 1 => .literal 15 0 2
    | 2 => .arithmetic .mul 4 2 2 3
    | 3 => .arithmetic .mul 5 3 3 4
    | 4 => .arithmetic .add 6 4 5 5
    | 5 => .equal 6 15 20 6
    | 6 => .arithmetic .mul 7 2 0 7
    | 7 => .arithmetic .mul 8 2 1 8
    | 8 => .arithmetic .mul 9 3 0 9
    | 9 => .arithmetic .mul 10 3 1 10
    | 10 => .arithmetic .add 11 7 10 11
    | 11 => .arithmetic .sub 12 8 9 12
    | 12 => .arithmetic .div 13 11 6 13
    | 13 => .arithmetic .div 14 12 6 21
    | 20 => .natural 3 1 21
    | _ => .halt 0

instance complexDivProgram_reals : NeZero complexDivProgram.realRegisters := ⟨by decide⟩
instance complexDivProgram_literals : NeZero complexDivProgram.literals := ⟨by decide⟩

theorem complexDiv_state_ext {s t : MachineState complexDivProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def complexDivPrefix (s : MachineState complexDivProgram) (b : ℕ) :
    MachineState complexDivProgram :=
  let pr := roundBits b (realValue (s.reals 2)*realValue (s.reals 2))
  let pi := roundBits b (realValue (s.reals 3)*realValue (s.reals 3))
  let den := roundBits b (realValue pr+realValue pi)
  { s with
    pc := 5
    reals := Function.update (Function.update (Function.update
      (Function.update s.reals 15 (roundBits b 0)) 4 pr) 5 pi) 6 den
    naturals := Function.update s.naturals 3 0 }

theorem complexDiv_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom complexDivProgram A tape s 5 = complexDivPrefix s b := by
  apply complexDiv_state_ext
  all_goals simp [runFrom, transition, complexDivProgram, hpc, hs, hp,
    complexDivPrefix, realOperation]

theorem complexDiv_prefix_values (s : MachineState complexDivProgram) (b : ℕ) :
    realValue ((complexDivPrefix s b).reals 6) =
      qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) ∧
      realValue ((complexDivPrefix s b).reals 15) = 0 := by
  constructor
  · simp [complexDivPrefix, qrRoundedAbsSq, qrRoundReal, pow_two]
  · simp [complexDivPrefix, roundBits, realValue, floatZero]

@[expose] noncomputable def complexDivBody (s : MachineState complexDivProgram) (b : ℕ) :
    MachineState complexDivProgram :=
  let p := roundBits b (realValue (s.reals 2)*realValue (s.reals 0))
  let pi := roundBits b (realValue (s.reals 2)*realValue (s.reals 1))
  let r := roundBits b (realValue (s.reals 3)*realValue (s.reals 0))
  let ri := roundBits b (realValue (s.reals 3)*realValue (s.reals 1))
  let nr := roundBits b (realValue p+realValue ri)
  let ni := roundBits b (realValue pi-realValue r)
  let qr := roundBits b (realValue nr/realValue (s.reals 6))
  let qi := roundBits b (realValue ni/realValue (s.reals 6))
  { s with
    pc := 21
    reals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
        s.reals 7 p) 8 pi) 9 r) 10 ri) 11 nr) 12 ni) 13 qr) 14 qi }

theorem complexDiv_body_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 5) (hs : s.status = .running) (hp : s.precision = some b)
    (hz : realValue (s.reals 15) = 0) (hd : realValue (s.reals 6) ≠ 0) :
    runFrom complexDivProgram A tape s 9 = complexDivBody s b := by
  apply complexDiv_state_ext
  all_goals simp [runFrom, transition, complexDivProgram, hpc, hs, hp, hz, hd,
    complexDivBody, realOperation]

@[expose] def complexDivRejected (s : MachineState complexDivProgram) :
    MachineState complexDivProgram :=
  { s with pc := 21, naturals := Function.update s.naturals 3 1 }

theorem complexDiv_rejected_body_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram)
    (hpc : s.pc = 5) (hs : s.status = .running)
    (hz : realValue (s.reals 15) = 0) (hd : realValue (s.reals 6) = 0) :
    runFrom complexDivProgram A tape s 2 = complexDivRejected s := by
  apply complexDiv_state_ext
  all_goals simp [runFrom, transition, complexDivProgram, hpc, hs, hz, hd, complexDivRejected]

theorem complexDiv_success_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) ≠ 0) :
    runFrom complexDivProgram A tape s 14 = complexDivBody (complexDivPrefix s b) b := by
  have hv := complexDiv_prefix_values s b
  have hd' : realValue ((complexDivPrefix s b).reals 6) ≠ 0 := by rw [hv.1]; exact hd
  rw [show 14=5+9 by omega, runFrom_add, complexDiv_prefix_steps A tape s b hpc hs hp]
  exact complexDiv_body_steps A tape (complexDivPrefix s b) b rfl hs hp hv.2 hd'

theorem complexDiv_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) = 0) :
    runFrom complexDivProgram A tape s 7 = complexDivRejected (complexDivPrefix s b) := by
  have hv := complexDiv_prefix_values s b
  have hd' : realValue ((complexDivPrefix s b).reals 6) = 0 := hv.1.trans hd
  rw [show 7=5+2 by omega, runFrom_add, complexDiv_prefix_steps A tape s b hpc hs hp]
  exact complexDiv_rejected_body_steps A tape (complexDivPrefix s b) rfl hs hv.2 hd'

theorem complexDiv_success_value (s : MachineState complexDivProgram) (b : ℕ) :
    (⟨realValue ((complexDivBody (complexDivPrefix s b) b).reals 13),
      realValue ((complexDivBody (complexDivPrefix s b) b).reals 14)⟩ : ℂ) =
      inverseComplexDiv b (⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)
        (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) := by
  rw [inverseComplexDiv, QRRealDivVM.roundComplex_div_real_components,
    inverseNumerator_components]
  apply Complex.ext <;>
    simp [complexDivBody, complexDivPrefix, qrRoundedAbsSq, qrRoundReal, pow_two]



@[expose] noncomputable def complexDivResult (s : MachineState complexDivProgram) : Option ℂ :=
  if s.naturals 3 = 0 then some ⟨realValue (s.reals 13), realValue (s.reals 14)⟩ else none

theorem complexDiv_success_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) ≠ 0) :
    ∀ i < 14, (runFrom complexDivProgram A tape s i).pc ≠ 21 := by
  have hr := complexDiv_success_steps A tape s b hpc hs hp hd
  have hrun : (runFrom complexDivProgram A tape s 14).status = .running := by rw [hr]; exact hs
  exact runFrom_prefix_avoids_halt A tape s 14 hrun 21 0 rfl

theorem complexDiv_rejected_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hd : qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) = 0) :
    ∀ i < 7, (runFrom complexDivProgram A tape s i).pc ≠ 21 := by
  have hr := complexDiv_rejected_steps A tape s b hpc hs hp hd
  have hrun : (runFrom complexDivProgram A tape s 7).status = .running := by rw [hr]; exact hs
  exact runFrom_prefix_avoids_halt A tape s 7 hrun 21 0 rfl

theorem complexDiv_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    ∃ steps ≤ 14,
      let t := runFrom complexDivProgram A tape s steps
      t.pc = 21 ∧ t.status = .running ∧ t.precision = some b ∧
        t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
        complexDivResult t =
          (if qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) = 0 then none
          else some (inverseComplexDiv b (⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)
            (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ))) ∧
        ∀ i < steps, (runFrom complexDivProgram A tape s i).pc ≠ 21 := by
  by_cases hd : qrRoundedAbsSq b (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) = 0
  · have hr := complexDiv_rejected_steps A tape s b hpc hs hp hd
    have ha := complexDiv_rejected_active A tape s b hpc hs hp hd
    have hv : complexDivResult (complexDivRejected (complexDivPrefix s b)) = none := by
      simp [complexDivResult, complexDivRejected]
    have hret :
        let t := runFrom complexDivProgram A tape s 7
        t.pc = 21 ∧ t.status = .running ∧ t.precision = some b ∧
          t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
          complexDivResult t = none ∧
          ∀ i < 7, (runFrom complexDivProgram A tape s i).pc ≠ 21 := by
      rw [hr]
      exact ⟨rfl, hs, hp, rfl, rfl, hv, ha⟩
    exact ⟨7, by decide, by simpa only [ite_eq_left hd] using hret⟩
  · have hr := complexDiv_success_steps A tape s b hpc hs hp hd
    have ha := complexDiv_success_active A tape s b hpc hs hp hd
    have hv : complexDivResult (complexDivBody (complexDivPrefix s b) b) =
        some (inverseComplexDiv b (⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)
          (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ)) := by
      simp only [complexDivResult, complexDivBody, complexDivPrefix,
        Function.update_self, ite_true]
      exact congrArg (some : ℂ → Option ℂ) (complexDiv_success_value s b)
    have hret :
        let t := runFrom complexDivProgram A tape s 14
        t.pc = 21 ∧ t.status = .running ∧ t.precision = some b ∧
          t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
          complexDivResult t =
            some (inverseComplexDiv b (⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)
              (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ)) ∧
          ∀ i < 14, (runFrom complexDivProgram A tape s i).pc ≠ 21 := by
      rw [hr]
      exact ⟨rfl, hs, hp, rfl, rfl, hv, ha⟩
    exact ⟨14, le_rfl, by simpa only [ite_eq_right hd] using hret⟩

theorem complexDiv_actual_error {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState complexDivProgram) (b : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hw : (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) ≠ 0)
    (hsmall : roundingUnit b ≤ 1/64) :
    ‖(⟨realValue ((runFrom complexDivProgram A tape s 14).reals 13),
      realValue ((runFrom complexDivProgram A tape s 14).reals 14)⟩ : ℂ) -
      (⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)/
        (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ)‖ ≤
      16*roundingUnit b*
        ‖(⟨realValue (s.reals 0), realValue (s.reals 1)⟩ : ℂ)/
          (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ)‖ := by
  have hd := inverseComplexDiv_den_nonzero b hb
    (⟨realValue (s.reals 2), realValue (s.reals 3)⟩ : ℂ) hw
  rw [complexDiv_success_steps A tape s b hpc hs hp hd, complexDiv_success_value]
  exact inverseComplexDiv_error b hb _ _ hw hsmall

theorem complexDivProgram_inputFree : InputFree complexDivProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.InverseDivVM
