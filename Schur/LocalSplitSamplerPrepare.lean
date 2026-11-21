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

theorem split_sampler_prepare {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=130) (h : SplitThresholdContext s b p used) (hr : s.naturals 132=r) :
    let t := runFrom splitProgram A tape s 12
    SplitThresholdContext t b p used ∧ t.pc=3200 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=p.width ∧ t.naturals 4=p.terms ∧ t.naturals 5=p.ell ∧
      t.naturals 6=p.m*r ∧ t.naturals 7=sampleBase p.work p.m ∧ t.naturals 8=used ∧
      t.naturals 9=p.cap ∧ t.naturals 18=p.m ∧ t.naturals 19=r ∧
      t.naturals 132=r ∧ t.naturals 160=p.m*r ∧
      realValue (t.reals 13)=samplerReducedLog b p.terms 2 ∧
      realValue (t.reals 22)=samplerRoundedPi b p.terms := by
  let t := runFrom splitProgram A tape s 12
  have ci : SplitInputs t b p used := by
    constructor <;>simp [t,runFrom,transition,hpc,hr,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,hr,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,hr,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation]⟩
  refine ⟨ct,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,hr,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation]

#print axioms split_sampler_prepare
end SchurFormal.LocalSplitVM
