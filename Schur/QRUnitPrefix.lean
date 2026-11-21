module

public import Schur.QRUnitMemory

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRNormVM
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitPrefixLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

theorem unit_initial_norm {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k : Fin width) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hsrc : s.naturals 17=src)
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k.val) :
    let t := runFrom unitProgram A tape s (11*width+20)
    UnitContext t b width src dst k.val ∧ t.pc=43 ∧
      t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      realValue (t.reals 16)=qrRoundedNorm b
        (List.ofFn (ofLp (unitVector width s.memory src))) ∧
      (⟨realValue (t.reals 17),realValue (t.reals 18)⟩ : ℂ)=unitVector width s.memory src k := by
  let p := unitInitialize s b
  have cp := unit_initialize_context s b width src dst k.val hs hp hw hsrc hdst hk
  have p3 : p.naturals 3=width := by simp [p,unitInitialize,hw]
  have p4 : p.naturals 4=src := by simp [p,unitInitialize,hsrc]
  let q := runFrom unitProgram A tape p (11*width+6)
  have hq := unit_normX_call unitFallback A tape p b width src hb rfl cp.status cp.precision p3 p4
  have cq := unit_context_call p q b width src dst k.val cp hq.1
  have hm := unit_norm_middle_steps A tape q hq.2.1 cq.status cq.one cq.two
  have hexec : runFrom unitProgram A tape s (11*width+20)=unitNormMiddle q := by
    rw [show 11*width+20=7+(11*width+6+7) by omega,runFrom_add,
      unit_initialize_steps A tape s b hpc hs hp,runFrom_add]
    exact hm
  have qm : q.memory=s.memory := hq.2.2.1
  have qnorm : realValue (q.reals 6)=
      qrRoundedNorm b ((List.range width).map (normMemoryVector s.memory src)) := hq.2.2.2
  have hnorm : realValue ((unitNormMiddle q).reals 16)=
      qrRoundedNorm b (List.ofFn (ofLp (unitVector width s.memory src))) := by
    change realValue (q.reals 6)=_
    rw [unit_norm_list] at qnorm
    exact qnorm
  have hz : (⟨realValue ((unitNormMiddle q).reals 17),
      realValue ((unitNormMiddle q).reals 18)⟩ : ℂ)=unitVector width s.memory src k := by
    change (⟨realValue (q.memory (q.naturals 17+2*q.naturals 19)),
      realValue (q.memory (q.naturals 17+2*q.naturals 19+1))⟩ : ℂ)=_
    rw [cq.src,cq.leading,qm]
    rfl
  rw [hexec]
  exact ⟨unitNormMiddle_context q b width src dst k.val cq,rfl,hq.2.2.1,
    hq.1.usedBits,hnorm,hz⟩

theorem unit_phase_route {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst k : ℕ) (hb : 2≤b)
    (hpc : s.pc=43) (hc : UnitContext s b width src dst k) :
    ∃ steps≤15,
      let t := runFrom unitProgram A tape s steps
      UnitContext t b width src dst k ∧ t.pc=70 ∧ t.memory=s.memory ∧
        t.usedBits=s.usedBits ∧
        (∀ r : Fin 32,14≤r.val → r.val<19 → t.reals r=s.reals r) ∧
        (realValue (s.reals 16)≠0 →
          (⟨realValue (t.reals 19),realValue (t.reals 20)⟩ : ℂ)=
            qrRoundedPhase b (⟨realValue (s.reals 17),realValue (s.reals 18)⟩ : ℂ)) := by
  by_cases hn : realValue (s.reals 16)=0
  · have he := unit_phase_zero_skip A tape s hpc hc.status hc.realZero hn
    have hr :
        let t := runFrom unitProgram A tape s 1
        UnitContext t b width src dst k ∧ t.pc=70 ∧ t.memory=s.memory ∧
          t.usedBits=s.usedBits ∧
          (∀ r : Fin 32,14≤r.val → r.val<19 → t.reals r=s.reals r) ∧
          (realValue (s.reals 16)≠0 →
            (⟨realValue (t.reals 19),realValue (t.reals 20)⟩ : ℂ)=
              qrRoundedPhase b (⟨realValue (s.reals 17),realValue (s.reals 18)⟩ : ℂ)) := by
      rw [he]
      exact ⟨unit_context_pc s b width src dst k hc 70,rfl,rfl,rfl,
        fun _ _ _ => rfl,fun h => False.elim (h hn)⟩
    exact ⟨1,by decide,hr⟩
  · let p := unitPhaseStart s
    have cp := unitPhaseStart_context s b width src dst k hc
    let q := runFrom unitProgram A tape p 9
    have hq := unit_phase_call unitFallback A tape p b hb rfl cp.status cp.precision
    have cq := unit_context_call p q b width src dst k cp hq.1
    have hexec : runFrom unitProgram A tape s 15=unitPhaseFinish q := by
      rw [show 15=3+(9+3) by decide,runFrom_add,
        unit_phase_start_steps A tape s hpc hc.status hc.realZero hn,runFrom_add]
      exact unit_phase_finish_steps A tape q hq.2.1 cq.status
    have hframe (r : Fin 32) (h14 : 14≤r.val) (h19 : r.val<19) :
        (unitPhaseFinish q).reals r=s.reals r := by
      have hn19 : r≠19 := by intro he;subst r;omega
      have hn20 : r≠20 := by intro he;subst r;omega
      have hn0 : r≠0 := by intro he;subst r;omega
      have hn1 : r≠1 := by intro he;subst r;omega
      simp only [unitPhaseFinish,Function.update_of_ne hn20,Function.update_of_ne hn19]
      have hr : q.reals r=p.reals r := hq.1.reals r h14
      exact hr.trans (by simp [p,unitPhaseStart,hn0,hn1])
    have hz : (⟨realValue ((unitPhaseFinish q).reals 19),
        realValue ((unitPhaseFinish q).reals 20)⟩ : ℂ)=
        qrRoundedPhase b (⟨realValue (s.reals 17),realValue (s.reals 18)⟩ : ℂ) := by
      have qv : (⟨realValue (q.reals 8),realValue (q.reals 9)⟩ : ℂ)=
          qrRoundedPhase b (⟨realValue (p.reals 0),realValue (p.reals 1)⟩ : ℂ) := hq.2.2.2
      have qv2 : (⟨realValue (q.reals 8),realValue (q.reals 9)⟩ : ℂ)=
          qrRoundedPhase b (⟨realValue (s.reals 17),realValue (s.reals 18)⟩ : ℂ) := by
        simpa [p,unitPhaseStart] using qv
      simpa [unitPhaseFinish] using qv2
    have hr :
        let t := runFrom unitProgram A tape s 15
        UnitContext t b width src dst k ∧ t.pc=70 ∧ t.memory=s.memory ∧
          t.usedBits=s.usedBits ∧
          (∀ r : Fin 32,14≤r.val → r.val<19 → t.reals r=s.reals r) ∧
          (realValue (s.reals 16)≠0 →
            (⟨realValue (t.reals 19),realValue (t.reals 20)⟩ : ℂ)=
              qrRoundedPhase b (⟨realValue (s.reals 17),realValue (s.reals 18)⟩ : ℂ)) := by
      rw [hexec]
      exact ⟨unitPhaseFinish_context q b width src dst k cq,rfl,hq.2.2.1,
        hq.1.usedBits,hframe,fun _ => hz⟩
    exact ⟨15,le_rfl,hr⟩

end SchurFormal.QRUnitVM
