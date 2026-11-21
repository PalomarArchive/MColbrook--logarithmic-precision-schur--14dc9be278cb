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

theorem split_padding_to_scan_sample {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=3760) (h : SplitThresholdContext s b p used)  :
    let t := runFrom splitProgram A tape s 5
    SplitThresholdContext t b p used ∧ t.pc=3770 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=2*p.m*p.m ∧ t.naturals 4=rangeO p.work p.m ∧ realValue (t.reals 0)=-(p.R^100/4) ∧ realValue (t.reals 1)=p.R^100/4 := by
  let t := runFrom splitProgram A tape s 5
  have ci : SplitInputs t b p used := by constructor <;>simp [t,runFrom,transition,hpc,copyO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have cc : SplitContext t b p used := by
    constructor
    · exact ci
    all_goals simp [t,runFrom,transition,hpc,copyO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]
  have ct : SplitThresholdContext t b p used := ⟨cc,by simp [t,runFrom,transition,hpc,copyO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]⟩
  refine ⟨ct,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,copyO_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,h.lower,naturalOperation,yBase]

#print axioms split_padding_to_scan_sample
end SchurFormal.LocalSplitVM