module
public import Schur.BFSLevelReadyBasisValue
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false
theorem numerical_basis_ready_of_order {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : FairBitTape cap) (s : MachineState (levelProgram k))
    (m : ℕ) (hOrder : s.naturals 5=m)
    (out : LocalSplitResult (m))
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running)
    (hrank : s.naturals 196=out.rank.val)
    (hidentity : s.naturals 197=(if out.rank.val=0 ∨ out.rank.val=m then 1 else 0))
    (hflag : s.naturals 198=0) (hentry : s.naturals 199=out.nextEntry)
    (hbasis : if out.rank.val=0 ∨ out.rank.val=m then out.basis=1
      else memoryMatrix (m) (s.naturals 15) s.memory=out.basis)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hzero : realValue (s.reals 8)=0) (hone : realValue (s.reals 9)=1) :
    ∃ T, T ≤ 8*m*m+5*m+22 ∧
      let f := runFrom (levelProgram k) A tape s T
      f.pc=controlLabel k 90 (by decide) ∧ f.status=.running ∧
      memoryMatrix (m) (s.naturals 15) f.memory=out.basis ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.reals=s.reals ∧
      f.naturals 6=out.rank.val ∧ f.naturals 7=out.nextEntry ∧
      (∀ r : Fin ((levelProgram k).extraNaturals+3), (r.val<32 ∨ 41 ≤ r.val) →
        r≠6 → r≠7 → f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧
      ∀ a, a<s.naturals 15 ∨ s.naturals 15+2*m*m ≤ a →
        f.memory a=s.memory a := by
  subst m
  exact numerical_basis_ready k A tape s out hpc hs hrank hidentity hflag hentry
    hbasis hz h1 h2 hzero hone
end SchurFormal.BFSLevelVM
