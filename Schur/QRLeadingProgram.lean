module

public import Schur.HouseholderRounded
public import Schur.ExecutionComposition
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRLeadingVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem roundComplex_mul_real_components (b : ℕ) (z : ℂ) (r : ℝ) :
    roundComplex b (z*(r : ℂ)) =
      ⟨qrRoundReal b (z.re*r),qrRoundReal b (z.im*r)⟩ := by
  apply Complex.ext <;> simp [roundComplex,qrRoundReal]

@[expose] def leadingProgram : Program where
  extraLabels := 4
  realRegisters := 9
  extraNaturals := 0
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .arithmetic .mul 5 2 4 1
    | 1 => .arithmetic .mul 6 3 4 2
    | 2 => .arithmetic .add 7 0 5 3
    | 3 => .arithmetic .add 8 1 6 4
    | _ => .halt 0

instance leadingProgram_reals : NeZero leadingProgram.realRegisters := ⟨by decide⟩
instance leadingProgram_literals : NeZero leadingProgram.literals := ⟨by decide⟩

theorem leading_state_ext {s t : MachineState leadingProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def leadingAfter (s : MachineState leadingProgram) (b : ℕ) :
    MachineState leadingProgram :=
  let p := roundBits b (realValue (s.reals 2)*realValue (s.reals 4))
  let q := roundBits b (realValue (s.reals 3)*realValue (s.reals 4))
  let r5 := Function.update s.reals 5 p
  let r6 := Function.update r5 6 q
  let r7 := Function.update r6 7 (roundBits b (realValue (s.reals 0)+realValue p))
  let r8 := Function.update r7 8 (roundBits b (realValue (s.reals 1)+realValue q))
  {s with pc:=4,reals:=r8}

theorem leading_entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState leadingProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    runFrom leadingProgram A tape s 4=leadingAfter s b := by
  apply leading_state_ext
  all_goals simp [runFrom,transition,leadingProgram,leadingAfter,hpc,hs,hp,realOperation]

theorem leading_actual_value (s : MachineState leadingProgram) (b : ℕ) :
    (⟨realValue ((leadingAfter s b).reals 7),realValue ((leadingAfter s b).reals 8)⟩ : ℂ)=
      roundComplex b ((⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)+
        roundComplex b ((⟨realValue (s.reals 2),realValue (s.reals 3)⟩ : ℂ)*
          (realValue (s.reals 4) : ℂ))) := by
  rw [roundComplex_mul_real_components]
  apply Complex.ext <;> simp [leadingAfter,roundComplex,qrRoundReal]

theorem leading_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState leadingProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hphase : (⟨realValue (s.reals 2),realValue (s.reals 3)⟩ : ℂ)=
      qrRoundedPhase b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) :
    let t := runFrom leadingProgram A tape s 4
    t.pc=4 ∧ t.status=.running ∧ t.precision=some b ∧
      t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      (⟨realValue (t.reals 7),realValue (t.reals 8)⟩ : ℂ)=
        qrRoundedLeadingUpdate b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)
          (realValue (s.reals 4)) := by
  rw [leading_entry_steps A tape s b hpc hs hp]
  have hv := leading_actual_value s b
  rw [hphase] at hv
  exact ⟨rfl,hs,hp,rfl,rfl,hv⟩

theorem leading_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState leadingProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    ∀ i<4,(runFrom leadingProgram A tape s i).pc≠4 := by
  have hr := leading_entry_steps A tape s b hpc hs hp
  have hrun : (runFrom leadingProgram A tape s 4).status=.running := by rw [hr];exact hs
  exact runFrom_prefix_avoids_halt A tape s 4 hrun 4 0 rfl

theorem leadingProgram_inputFree : InputFree leadingProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.QRLeadingVM
