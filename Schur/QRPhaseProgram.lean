module

public import Schur.QRRealDivProgram
public import Schur.HouseholderRounded
public import Schur.ExactRepresentation
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRPhaseVM
open SchurFormal.Operational
open SchurFormal.QRRealDivVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def phaseProgram : Program where
  extraLabels := 11
  realRegisters := 10
  extraNaturals := 0
  literals := 2
  constants := fun i => if i.val=0 then 0 else 1
  code pc := match pc.val with
    | 0 => .literal 2 0 1
    | 1 => .arithmetic .mul 3 0 0 2
    | 2 => .arithmetic .mul 4 1 1 3
    | 3 => .arithmetic .add 5 3 4 4
    | 4 => .arithmetic .add 6 2 5 5
    | 5 => .squareRoot 7 6 6
    | 6 => .equal 7 2 9 7
    | 7 => .arithmetic .div 8 0 7 8
    | 8 => .arithmetic .div 9 1 7 11
    | 9 => .literal 8 1 10
    | 10 => .literal 9 0 11
    | _ => .halt 0

instance phaseProgram_reals : NeZero phaseProgram.realRegisters := ⟨by decide⟩
instance phaseProgram_literals : NeZero phaseProgram.literals := ⟨by decide⟩

theorem phase_state_ext {s t : MachineState phaseProgram}
    (hpc : s.pc=t.pc) (hr : s.reals=t.reals) (hn : s.naturals=t.naturals)
    (hm : s.memory=t.memory) (hp : s.precision=t.precision)
    (hb : s.usedBits=t.usedBits) (hs : s.status=t.status) : s=t := by
  cases s
  cases t
  simp_all

@[expose] noncomputable def phasePrefix (s : MachineState phaseProgram) (b : ℕ) :
    MachineState phaseProgram :=
  let p := roundBits b (realValue (s.reals 0)*realValue (s.reals 0))
  let q := roundBits b (realValue (s.reals 1)*realValue (s.reals 1))
  let a := roundBits b (realValue p+realValue q)
  let r := roundBits b (0+realValue a)
  let r2 := Function.update s.reals 2 (roundBits b 0)
  let r3 := Function.update r2 3 p
  let r4 := Function.update r3 4 q
  let r5 := Function.update r4 5 a
  let r6 := Function.update r5 6 r
  let r7 := Function.update r6 7 (roundBits b (Real.sqrt (realValue r)))
  {s with pc:=6, reals:=r7}

theorem phase_prefix_norm (s : MachineState phaseProgram) (b : ℕ) :
    realValue ((phasePrefix s b).reals 7) =
      qrRoundedNorm b [⟨realValue (s.reals 0),realValue (s.reals 1)⟩] := by
  simp [phasePrefix,qrRoundedNorm,qrNormSqAux,qrRoundedAbsSq,qrRoundReal,pow_two]

theorem phase_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState phaseProgram) (b : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    runFrom phaseProgram A tape s 6 = phasePrefix s b := by
  have hz : realValue (roundBits b 0)=0 := by simp [roundBits,realValue,floatZero]
  have hn : 0 ≤ qrRoundReal b (0+qrRoundedAbsSq b
      (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) :=
    qrRoundReal_nonneg b hb _ (by simpa using qrRoundedAbsSq_nonneg b hb _)
  have hnn : 0 ≤ realValue (roundBits b (0+realValue (roundBits b
      (realValue (roundBits b (realValue (s.reals 0)*realValue (s.reals 0)))+
        realValue (roundBits b (realValue (s.reals 1)*realValue (s.reals 1))))))) := by
    simpa only [qrRoundReal,qrRoundedAbsSq,pow_two] using hn
  simp only [zero_add] at hnn
  apply phase_state_ext
  all_goals simp [runFrom,transition,phaseProgram,hpc,hs,hp,hz,
    phasePrefix,realOperation,not_lt.mpr hnn]

@[expose] noncomputable def phaseFinish (s : MachineState phaseProgram) (b : ℕ) :
    MachineState phaseProgram :=
  if realValue (s.reals 7)=0 then
    {s with pc:=11, reals:=Function.update (Function.update s.reals
      8 (roundBits b 1)) 9 (roundBits b 0)}
  else
    let r8 := Function.update s.reals 8
      (roundBits b (realValue (s.reals 0)/realValue (s.reals 7)))
    let r9 := Function.update r8 9
      (roundBits b (realValue (s.reals 1)/realValue (s.reals 7)))
    {s with pc:=11, reals:=r9}

theorem phase_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState phaseProgram) (b : ℕ)
    (hpc : s.pc=6) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : realValue (s.reals 2)=0) :
    runFrom phaseProgram A tape s 3 = phaseFinish s b := by
  by_cases he : realValue (s.reals 7)=0
  · apply phase_state_ext
    all_goals simp [runFrom,transition,phaseProgram,phaseFinish,hpc,hs,hp,hz,he]
  · apply phase_state_ext
    all_goals simp [runFrom,transition,phaseProgram,phaseFinish,hpc,hs,hp,hz,he,realOperation]

theorem phase_entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState phaseProgram) (b : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    runFrom phaseProgram A tape s 9 = phaseFinish (phasePrefix s b) b := by
  rw [show 9=6+3 by decide,runFrom_add,phase_prefix_steps A tape s b hb hpc hs hp]
  exact phase_finish_steps A tape _ b rfl hs hp
    (by simp [phasePrefix,roundBits,realValue,floatZero])

theorem phase_finish_value (s : MachineState phaseProgram) (b : ℕ) (hb : 2≤b) :
    (⟨realValue ((phaseFinish (phasePrefix s b) b).reals 8),
      realValue ((phaseFinish (phasePrefix s b) b).reals 9)⟩ : ℂ) =
      qrRoundedPhase b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ) := by
  have hone : realValue (roundBits b 1)=1 := by
    simpa using roundBits_exact_powerTwo b hb 0
  have h0 : (phasePrefix s b).reals 0=s.reals 0 := by simp [phasePrefix]
  have h1 : (phasePrefix s b).reals 1=s.reals 1 := by simp [phasePrefix]
  have hnorm := phase_prefix_norm s b
  have hzero : realValue (roundBits b 0)=0 := by simp [roundBits,realValue,floatZero]
  by_cases hz : qrRoundedNorm b [⟨realValue (s.reals 0),realValue (s.reals 1)⟩]=0
  · simp only [phaseFinish,hnorm,hz,ite_true,qrRoundedPhase,Function.update_self]
    apply Complex.ext <;> simp [hone,hzero]
  · rw [qrRoundedPhase,ite_eq_right hz,roundComplex_div_real_components]
    simp [phaseFinish,hnorm,hz,h0,h1,qrRoundReal]

theorem phase_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState phaseProgram) (b : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    let t := runFrom phaseProgram A tape s 9
    t.pc=11 ∧ t.status=.running ∧ t.precision=some b ∧
      t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      (⟨realValue (t.reals 8),realValue (t.reals 9)⟩ : ℂ)=
        qrRoundedPhase b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ) := by
  rw [phase_entry_steps A tape s b hb hpc hs hp]
  have hv := phase_finish_value s b hb
  have h1 : (phaseFinish (phasePrefix s b) b).pc=11 := by
    unfold phaseFinish
    split <;> rfl
  have h2 : (phaseFinish (phasePrefix s b) b).status=s.status := by
    unfold phaseFinish
    split <;> rfl
  have h3 : (phaseFinish (phasePrefix s b) b).precision=s.precision := by
    unfold phaseFinish
    split <;> rfl
  have h4 : (phaseFinish (phasePrefix s b) b).memory=s.memory := by
    unfold phaseFinish
    split <;> rfl
  have h5 : (phaseFinish (phasePrefix s b) b).usedBits=s.usedBits := by
    unfold phaseFinish
    split <;> rfl
  exact ⟨h1,h2.trans hs,h3.trans hp,h4,h5,hv⟩

theorem phase_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState phaseProgram) (b : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b) :
    ∀ i<9,(runFrom phaseProgram A tape s i).pc≠11 := by
  have hr := phase_entry_return A tape s b hb hpc hs hp
  exact runFrom_prefix_avoids_halt A tape s 9 hr.2.1 11 0 rfl

theorem phaseProgram_inputFree : InputFree phaseProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.QRPhaseVM
