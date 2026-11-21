module
public import Schur.LocalSplitControl
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_sample_scan_to_multiply {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3782) (h : SplitThresholdContext s b p used) (hflag : s.naturals 9=0) :
    let t := runFrom splitProgram A tape s 6
    SplitThresholdContext t b p used ∧ t.pc=3800 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 0=p.m ∧ t.naturals 3=p.work ∧ t.naturals 4=rangeO p.work p.m ∧ t.naturals 5=rangeA p.work p.m := by
  let t := runFrom splitProgram A tape s 6
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,scanO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,scanO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,scanO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,scanO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]

theorem split_multiply_to_scan_product {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3880) (h : SplitThresholdContext s b p used)  :
    let t := runFrom splitProgram A tape s 5
    SplitThresholdContext t b p used ∧ t.pc=3900 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=2*p.m*p.m ∧ t.naturals 4=rangeA p.work p.m ∧ realValue (t.reals 0)=-(p.R^100/4) ∧ realValue (t.reals 1)=p.R^100/4 := by
  let t := runFrom splitProgram A tape s 5
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,multiply_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,multiply_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,multiply_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,multiply_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]

theorem split_product_scan_to_factor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3912) (h : SplitThresholdContext s b p used) (hflag : s.naturals 9=0) :
    let t := runFrom splitProgram A tape s 8
    SplitThresholdContext t b p used ∧ t.pc=4000 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 48=p.m ∧ t.naturals 49=rangeA p.work p.m ∧ t.naturals 50=rangeR p.work p.m ∧ t.naturals 51=rangeU p.work p.m ∧ t.naturals 52=rangeScratch p.work p.m := by
  let t := runFrom splitProgram A tape s 8
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,scanA_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,scanA_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,scanA_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,scanA_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]

theorem split_factor_to_scan_left {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=5500) (h : SplitThresholdContext s b p used) (hflag : s.naturals 63=0) :
    let t := runFrom splitProgram A tape s 6
    SplitThresholdContext t b p used ∧ t.pc=5510 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=2*p.m*p.m ∧ t.naturals 4=rangeU p.work p.m ∧ realValue (t.reals 0)=-(p.R^100/4) ∧ realValue (t.reals 1)=p.R^100/4 := by
  let t := runFrom splitProgram A tape s 6
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,factor_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,factor_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,factor_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,factor_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]

theorem split_left_scan_to_triangular {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=5522) (h : SplitThresholdContext s b p used) (hflag : s.naturals 9=0) :
    let t := runFrom splitProgram A tape s 6
    SplitThresholdContext t b p used ∧ t.pc=5530 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=2*p.m*p.m ∧ t.naturals 4=rangeR p.work p.m ∧ realValue (t.reals 0)=-(p.R^100/4) ∧ realValue (t.reals 1)=p.R^100/4 := by
  let t := runFrom splitProgram A tape s 6
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,scanU_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,scanU_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,scanU_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,scanU_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]

theorem split_triangular_scan_to_adjoint {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=5542) (h : SplitThresholdContext s b p used) (hflag : s.naturals 9=0) :
    let t := runFrom splitProgram A tape s 5
    SplitThresholdContext t b p used ∧ t.pc=5600 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=p.m ∧ t.naturals 4=rangeU p.work p.m ∧ t.naturals 5=p.basis := by
  let t := runFrom splitProgram A tape s 5
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,scanR_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,scanR_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,scanR_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,scanR_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,hflag,naturalOperation,yBase]

inductive SplitGuardPhase where
  | newton | projector | rank | sampler | sample | product | factor | left | triangular
@[expose] def splitGuardReturn : SplitGuardPhase→Fin 6000
  | .newton=>2899 | .projector=>3092 | .rank=>3174 | .sampler=>3649 | .sample=>3782
  | .product=>3912 | .factor=>5500 | .left=>5522 | .triangular=>5542
@[expose] def splitGuardFlag : SplitGuardPhase→Fin 192
  | .newton=>108 | .rank=>8 | .sampler=>15 | .factor=>63 | _=>9
@[expose] def splitRejected (s : MachineState splitProgram) : MachineState splitProgram :=
  {s with pc:=5999,naturals:=Function.update s.naturals 134 1}

theorem split_guard_rejected_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (phase : SplitGuardPhase)
    (hpc : s.pc=splitGuardReturn phase) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hflag : s.naturals (splitGuardFlag phase)≠0) :
    runFrom splitProgram A tape s 3=splitRejected s := by
  cases phase <;> simp only [splitGuardReturn,splitGuardFlag] at hpc hflag
  all_goals apply split_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,hflag,newton_return,scanP_return,rank_return,
    sampler_return,scanO_return,scanA_return,factor_return,scanU_return,scanR_return,splitRejected]

#print axioms split_sample_scan_to_multiply
#print axioms split_multiply_to_scan_product
#print axioms split_product_scan_to_factor
#print axioms split_factor_to_scan_left
#print axioms split_left_scan_to_triangular
#print axioms split_triangular_scan_to_adjoint
#print axioms split_guard_rejected_steps
end SchurFormal.LocalSplitVM
