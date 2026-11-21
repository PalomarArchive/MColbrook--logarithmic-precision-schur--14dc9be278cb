module
public import Schur.LocalSplitControl
public import Schur.StoredSign
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_newton_prepare {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=334) (h : SplitContext s b p used) (hb : 2≤b) (storage : StorageInvariant s) :
    let t := runFrom splitProgram A tape s 12
    SplitThresholdContext t b p used ∧ t.pc=400 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 96=p.m ∧ t.naturals 97=yBase p.work p.m ∧
      t.naturals 98=inverseR p.work p.m ∧ t.naturals 99=inverseU p.work p.m ∧
      t.naturals 100=inverseX p.work p.m ∧ t.naturals 101=inverseScratch p.work p.m ∧
      t.naturals 102=p.count ∧ realValue (t.reals 32)=-(p.R^100/4) ∧
      realValue (t.reals 33)=p.R^100/4 := by
  let t := runFrom splitProgram A tape s 12
  have valid := storage
  simp only [StorageInvariant,h.precision] at valid
  have neg := roundBits_neg_stored b hb (s.reals 129) (valid.2.1 129)
  have roundZero : realValue (roundBits b 0)=0 := by simp [roundBits,realValue,floatZero]
  have literalZero : realValue (roundBits b (splitProgram.constants 0:ℝ))=0 := by
    have lit : (splitProgram.constants 0:ℝ)=0 := by
      rw [split_program_constants]
      norm_num [splitConstants]
    rw [lit]
    simp [roundBits,realValue,floatZero]
  have ctx : SplitContext t b p used := by
    constructor
    · constructor
      all_goals simp [t,runFrom,transition,hpc,shift_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,naturalOperation,realOperation,literalZero,splitConstants,roundZero]
    all_goals simp [t,runFrom,transition,hpc,shift_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,naturalOperation,realOperation,literalZero,splitConstants,roundZero]
  have lower : realValue (t.reals 160)=-(p.R^100/4) := by
    simpa [t,runFrom,transition,hpc,shift_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,naturalOperation,realOperation,literalZero,splitConstants,roundZero] using neg
  refine ⟨⟨ctx,lower⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,shift_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,naturalOperation,realOperation,literalZero,splitConstants,roundZero]
  simpa [t,runFrom,transition,hpc,shift_return,h.status,h.precision,h.order,h.input,h.basis,h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,h.identity,h.flag,h.y,h.entries,h.inverseR,h.inverseU,h.inverseX,h.inverseScratch,h.sample,h.rangeO,h.rangeA,h.rangeR,h.rangeU,h.rangeScratch,h.qTemporary,h.zero,h.one,h.two,h.four,h.ten,h.sixteen,h.twenty,naturalOperation,realOperation,literalZero,splitConstants,roundZero] using neg

#print axioms split_newton_prepare
end SchurFormal.LocalSplitVM


