module
public import Schur.LocalSplitControl
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_initialization_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hpc : s.pc=0) (h : SplitInputs s b p used) :
    let t := runFrom splitProgram A tape s 35
    SplitContext t b p used ∧ t.pc=300 ∧ t.memory=s.memory ∧ t.usedBits=s.usedBits ∧
      t.naturals 3=p.m ∧ t.naturals 4=(if p.horizontal then 1 else 0) ∧
      t.naturals 5=p.input ∧ t.naturals 6=yBase p.work p.m ∧
      realValue (t.reals 0)=p.cut := by
  let t := runFrom splitProgram A tape s 35
  have ctx : SplitContext t b p used := by
    constructor
    · constructor
      all_goals simp [t,runFrom,transition,hpc,h.status,h.precision,h.order,h.input,h.basis,
        h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,
        naturalOperation]
    all_goals simp [t,runFrom,transition,hpc,h.status,h.precision,h.order,h.input,h.basis,
      h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,
      naturalOperation,yBase,inverseR,inverseU,inverseX,inverseScratch,sampleBase,rangeO,rangeA,
      rangeR,rangeU,rangeScratch,qTemporary] <;> ring
  refine ⟨ctx,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [t,runFrom,transition,hpc,h.status,h.precision,h.order,h.input,h.basis,
    h.work,h.used,h.cap,h.count,h.width,h.terms,h.ell,h.horizontal,h.cut,h.threshold,h.logTwo,h.pi,
    naturalOperation,yBase]

#print axioms split_initialization_return
end SchurFormal.LocalSplitVM
