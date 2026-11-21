module
public import Schur.BFSLevelSuffixFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure SuffixData where
  n : ℕ
  schur : ℕ
  frame : ℕ
  markers : ℕ
  scratch : ℕ
  left : ℕ
  raw : ℕ
  basis : ℕ
  newBasis : ℕ
  adjoint : ℕ
  R : ℝ

structure SuffixContext (k : LocalSplitKernel) (s : MachineState (levelProgram k)) (b : ℕ) (p : SuffixData) : Prop where
  status : s.status=.running
  precision : s.precision=some b
  order : s.naturals 0=p.n
  schur : s.naturals 9=p.schur
  frame : s.naturals 10=p.frame
  markers : s.naturals 11=p.markers
  scratch : s.naturals 26=p.scratch
  left : s.naturals 52=p.left
  raw : s.naturals 53=p.raw
  basis : s.naturals 54=p.basis
  newBasis : s.naturals 55=p.newBasis
  adjoint : s.naturals 56=p.adjoint
  zero : s.naturals 30=0
  one : s.naturals 31=1
  two : s.naturals 29=2
  flag : s.naturals 23=0
  lower : realValue (s.reals 14)=-(p.R^100/4)
  upper : realValue (s.reals 10)=p.R^100/4

theorem suffix_context_call (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (b : ℕ) (p : SuffixData) (h : SuffixContext k s b p) (f : SuffixCallFrame k s t) :
    SuffixContext k t b p := by
  have nlow (i : ℕ) (hi : i<32) (hi' : i<256) :
      t.naturals ⟨i,hi'⟩=s.naturals ⟨i,hi'⟩:=f.naturals _ (Or.inl hi)
  have nhigh (i : ℕ) (hi : 52 ≤ i) (hi' : i<256) :
      t.naturals ⟨i,hi'⟩=s.naturals ⟨i,hi'⟩:=f.naturals _ (Or.inr hi)
  constructor
  · exact f.status
  · exact f.precision.trans h.precision
  · exact (nlow 0 (by decide) (by decide)).trans h.order
  · exact (nlow 9 (by decide) (by decide)).trans h.schur
  · exact (nlow 10 (by decide) (by decide)).trans h.frame
  · exact (nlow 11 (by decide) (by decide)).trans h.markers
  · exact (nlow 26 (by decide) (by decide)).trans h.scratch
  · exact (nhigh 52 (by decide) (by decide)).trans h.left
  · exact (nhigh 53 (by decide) (by decide)).trans h.raw
  · exact (nhigh 54 (by decide) (by decide)).trans h.basis
  · exact (nhigh 55 (by decide) (by decide)).trans h.newBasis
  · exact (nhigh 56 (by decide) (by decide)).trans h.adjoint
  · exact (nlow 30 (by decide) (by decide)).trans h.zero
  · exact (nlow 31 (by decide) (by decide)).trans h.one
  · exact (nlow 29 (by decide) (by decide)).trans h.two
  · exact (nlow 23 (by decide) (by decide)).trans h.flag
  · exact (congrArg realValue (f.reals 14 (Or.inl (by change 14<16;decide)))).trans h.lower
  · exact (congrArg realValue (f.reals 10 (Or.inl (by change 10<16;decide)))).trans h.upper

end SchurFormal.BFSLevelVM
