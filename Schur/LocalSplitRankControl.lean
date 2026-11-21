module
public import Schur.LocalSplitControl
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_projector_to_rank {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3092) (h : SplitThresholdContext s b p used)
    (hflag : s.naturals 9=0) :
    let t := runFrom splitProgram A tape s 4
    SplitThresholdContext t b p used ∧ t.pc=3100 ∧ t.memory=s.memory ∧
      t.usedBits=s.usedBits ∧ t.naturals 3=p.m ∧ t.naturals 4=p.work := by
  let t := runFrom splitProgram A tape s 4
  have ci : SplitInputs t b p used := by
    constructor <;> simp [t,runFrom,transition,hpc,hflag,scanP_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,hflag,scanP_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,hflag,scanP_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,hflag,scanP_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]

theorem split_rank_commit {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3174) (h : SplitThresholdContext s b p used)
    (r : ℕ) (hflag : s.naturals 8=0) (hr : s.naturals 9=r) :
    let t := runFrom splitProgram A tape s 3
    SplitThresholdContext t b p used ∧ t.pc=122 ∧ t.memory=s.memory ∧
      t.usedBits=s.usedBits ∧ t.naturals 132=r := by
  let t := runFrom splitProgram A tape s 3
  have ci : SplitInputs t b p used := by
    constructor <;> simp [t,runFrom,transition,hpc,hflag,hr,rank_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,hflag,hr,rank_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,hflag,hr,rank_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,hflag,hr,rank_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]

theorem split_trivial_rank_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=122) (h : SplitThresholdContext s b p used) (hr : s.naturals 132=r)
    (htrivial : r=0 ∨ r=p.m) :
    ∃steps,steps≤3 ∧
      let t := runFrom splitProgram A tape s steps
      t.pc=5999 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
        t.memory=s.memory ∧ t.naturals 132=r ∧ t.naturals 133=1 ∧ t.naturals 134=0 ∧
        t.naturals 135=used := by
  by_cases hzero : r=0
  · refine ⟨2,by decide,?_⟩
    simp [runFrom,transition,hpc,h.status,h.precision,h.zero,h.flag,h.used,hr,hzero]
  · have hfull : r=p.m := htrivial.resolve_left hzero
    have hm0 : p.m≠0 := by rw [←hfull];exact hzero
    refine ⟨3,by decide,?_⟩
    simp [runFrom,transition,hpc,h.status,h.precision,h.zero,h.flag,h.used,h.order,hr,hzero,hfull,hm0]

theorem split_nontrivial_rank_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=122) (h : SplitThresholdContext s b p used) (hr : s.naturals 132=r)
    (hzero : r≠0) (hfull : r≠p.m) :
    runFrom splitProgram A tape s 2={s with pc:=130} := by
  simp [runFrom,transition,hpc,h.status,h.zero,h.order,hr,hzero,hfull]

#print axioms split_projector_to_rank
#print axioms split_rank_commit
#print axioms split_trivial_rank_return
#print axioms split_nontrivial_rank_steps
end SchurFormal.LocalSplitVM
