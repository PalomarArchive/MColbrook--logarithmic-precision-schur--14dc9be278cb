module

public import Schur.ExactRepresentation
public import Schur.ExecutionComposition
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRCoefficientVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def coefficientProgram : Program where
  extraLabels := 2
  realRegisters := 12
  extraNaturals := 0
  literals := 0
  constants := Fin.elim0
  code pc := match pc.val with
    | 0 => .arithmetic .add 0 10 10 1
    | 1 => .arithmetic .add 1 11 11 2
    | _ => .halt 0

instance coefficientProgram_reals : NeZero coefficientProgram.realRegisters := ⟨by decide⟩

@[expose] noncomputable def coefficientAfter (s : MachineState coefficientProgram) (b : ℕ) :
    MachineState coefficientProgram :=
  let r0 := Function.update s.reals 0
    (roundBits b (realValue (s.reals 10)+realValue (s.reals 10)))
  let r1 := Function.update r0 1
    (roundBits b (realValue (s.reals 11)+realValue (s.reals 11)))
  {s with pc:=2,reals:=r1}

theorem coefficient_entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState coefficientProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    runFrom coefficientProgram A tape s 2=coefficientAfter s b := by
  cases s
  simp_all [runFrom,transition,coefficientProgram,coefficientAfter,realOperation]

theorem rounded_double_stored (b : ℕ) (hb : 2≤b) (x : BinaryFloat) (hx : fitsPrecision b x) :
    realValue (roundBits b (realValue x+realValue x))=2*realValue x := by
  simpa only [zpow_one,mul_two,two_mul] using roundBits_exact_scaled b hb x hx 1

theorem coefficient_actual_value (s : MachineState coefficientProgram) (b : ℕ) (hb : 2≤b)
    (h10 : fitsPrecision b (s.reals 10)) (h11 : fitsPrecision b (s.reals 11)) :
    (⟨realValue ((coefficientAfter s b).reals 0),
      realValue ((coefficientAfter s b).reals 1)⟩ : ℂ)=
      2*(⟨realValue (s.reals 10),realValue (s.reals 11)⟩ : ℂ) := by
  apply Complex.ext <;>
    simp [coefficientAfter,rounded_double_stored b hb _ h10,rounded_double_stored b hb _ h11]

theorem coefficient_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState coefficientProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    ∀ i<2,(runFrom coefficientProgram A tape s i).pc≠2 := by
  have he := coefficient_entry_steps A tape s b hpc hs hp
  have hr : (runFrom coefficientProgram A tape s 2).status=.running := by rw [he];exact hs
  exact runFrom_prefix_avoids_halt A tape s 2 hr 2 0 rfl

theorem coefficientProgram_inputFree : InputFree coefficientProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.QRCoefficientVM
