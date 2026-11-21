module

public import Schur.QRUnitVector

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRNormVM SchurFormal.QRNormalizeVM
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitFinishLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

@[expose] noncomputable def unitResult (width dst : ℕ) (s : MachineState unitProgram) :
    Option (EuclideanSpace ℂ (Fin width)) :=
  if s.naturals 23=0 then some (unitVector width s.memory dst) else none

theorem unit_normalize_stage {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst k : ℕ)
    (v : EuclideanSpace ℂ (Fin width)) (hb : 2≤b)
    (hpc : s.pc=160) (hc : UnitContext s b width src dst k)
    (h3 : s.naturals 3=width) (h4 : s.naturals 4=dst)
    (hv : unitVector width s.memory dst=v) :
    ∃ steps≤25*width+20,
      let t := runFrom unitProgram A tape s steps
      t.pc=250 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
        unitResult width dst t=
          (if qrRoundedNorm b (List.ofFn (ofLp v))=0 then none
            else some (qrRoundedNormalize b v)) ∧
        ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a := by
  let q := runFrom unitProgram A tape s (11*width+6)
  have hq := unit_normV_call unitFallback A tape s b width dst hb hpc hc.status hc.precision h3 h4
  have cq := unit_context_call s q b width src dst k hc hq.1
  have qm : q.memory=s.memory := hq.2.2.1
  let p := unitNormalizeStart q
  have cp := unitNormalizeStart_context q b width src dst k cq
  have p3 : p.naturals 3=width := by simp [p,unitNormalizeStart,cq.width]
  have p4 : p.naturals 4=dst := by simp [p,unitNormalizeStart,cq.dst]
  have p5 : p.naturals 5=dst := by simp [p,unitNormalizeStart,cq.dst]
  have pv : unitVector width p.memory dst=v := by
    change unitVector width q.memory dst=v
    rw [qm]
    exact hv
  have pnorm : realValue (p.reals 2)=qrRoundedNorm b (List.ofFn (ofLp v)) := by
    change realValue (q.reals 6)=_
    have qnorm : realValue (q.reals 6)=
        qrRoundedNorm b ((List.range width).map (normMemoryVector s.memory dst)) := hq.2.2.2
    rw [unit_norm_list,hv] at qnorm
    exact qnorm
  have hpref : runFrom unitProgram A tape s (11*width+11)=p := by
    rw [show 11*width+11=(11*width+6)+5 by omega,runFrom_add]
    exact unit_normalize_start_steps A tape q hq.2.1 cq.status cq.zero
  by_cases hn : qrRoundedNorm b (List.ofFn (ofLp v))=0
  · have pd : realValue (p.reals 2)=0 := pnorm.trans hn
    let z := runFrom unitProgram A tape p 7
    have hz := unit_normalize_reject_call unitFallback A tape p b rfl cp.status cp.precision pd
    have cz := unit_context_call p z b width src dst k cp hz.1
    have zflag : z.naturals 9=1 := hz.2.2.2
    have zm : z.memory=s.memory := hz.2.2.1.trans qm
    have hfinish := unit_normalize_finish_steps A tape z hz.2.1 cz.status cz.zero
    have he : runFrom unitProgram A tape s (11*width+20)=unitNormalizeFinish z := by
      rw [show 11*width+20=(11*width+11)+(7+2) by omega,runFrom_add,hpref,runFrom_add]
      exact hfinish
    have hresult : unitResult width dst (unitNormalizeFinish z)=none := by
      change (if z.naturals 9=0 then some (unitVector width z.memory dst) else none)=none
      rw [zflag]
      rfl
    have hret :
        let t := runFrom unitProgram A tape s (11*width+20)
        t.pc=250 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
          unitResult width dst t=none ∧
          ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a := by
      rw [he]
      have hbz : z.usedBits=s.usedBits := hz.1.usedBits.trans hq.1.usedBits
      exact ⟨rfl,cz.status,cz.precision,hbz,hresult,fun a _ => congrFun zm a⟩
    exact ⟨11*width+20,by omega,by simpa only [ite_eq_left hn] using hret⟩
  · have pd : realValue (p.reals 2)≠0 := by rw [pnorm];exact hn
    have pnorm' : realValue (p.reals 2)=qrRoundedNorm b
        (List.ofFn (ofLp (normalizeBufferVector width p.memory dst))) := by
      change realValue (p.reals 2)=qrRoundedNorm b (List.ofFn (ofLp (unitVector width p.memory dst)))
      rw [pv]
      exact pnorm
    let z := runFrom unitProgram A tape p (14*width+7)
    have hz := unit_normalize_success_call unitFallback A tape p b width dst rfl cp.status cp.precision
      p3 p4 p5 pd pnorm'
    have cz := unit_context_call p z b width src dst k cp hz.1
    have zflag : z.naturals 9=0 := hz.2.2.1
    have zv : unitVector width z.memory dst=qrRoundedNormalize b v := by
      have hzv : unitVector width z.memory dst=qrRoundedNormalize b (unitVector width p.memory dst) :=
        hz.2.2.2.1
      rw [pv] at hzv
      exact hzv
    have hfinish := unit_normalize_finish_steps A tape z hz.2.1 cz.status cz.zero
    have he : runFrom unitProgram A tape s (25*width+20)=unitNormalizeFinish z := by
      rw [show 25*width+20=(11*width+11)+(14*width+7+2) by omega,runFrom_add,hpref,runFrom_add]
      exact hfinish
    have hresult : unitResult width dst (unitNormalizeFinish z)=some (qrRoundedNormalize b v) := by
      change (if z.naturals 9=0 then some (unitVector width z.memory dst) else none)=_
      rw [zflag]
      exact congrArg some zv
    have hmem (a : ℕ) (ha : ∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) :
        (unitNormalizeFinish z).memory a=s.memory a := by
      have hm : z.memory a=p.memory a := hz.2.2.2.2 a ha
      exact hm.trans (congrFun qm a)
    have hret :
        let t := runFrom unitProgram A tape s (25*width+20)
        t.pc=250 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
          unitResult width dst t=some (qrRoundedNormalize b v) ∧
          ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a := by
      rw [he]
      have hbz : z.usedBits=s.usedBits := hz.1.usedBits.trans hq.1.usedBits
      exact ⟨rfl,cz.status,cz.precision,hbz,hresult,hmem⟩
    exact ⟨25*width+20,le_rfl,by simpa only [ite_eq_right hn] using hret⟩

end SchurFormal.QRUnitVM
