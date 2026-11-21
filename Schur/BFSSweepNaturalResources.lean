module
public import Schur.BFSSweepContext
public import Schur.BFSLevelSuffixSetupBounds
public import Schur.LocalSplitNaturalResources
public import Schur.BFSActualSplitInputs
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure SweepNaturalResources (p : Controls) (d : SweepData) (M : ℕ) : Prop where
  suffix : SuffixNaturalResources d.toSuffixData M
  cells : d.cells+4*d.n+4≤M
  snapshot : d.snapshot+d.n+1≤M
  compact : d.compact+2*d.n*d.n+1≤M
  localBasis : d.localBasis+2*d.n*d.n+2*d.n+2≤M
  workspace : LocalSplitWorkspace.envelope d.workspace d.n≤M
  reserve : p.entryCap+d.n*d.n≤M
  literals : splitNativeLiteralBudget≤M
  words : 6*2^p.wordWidth≤M
  series : (2*p.seriesCount+4)^2≤M

theorem SweepNaturalResources.four (p : Controls) (d : SweepData) (M : ℕ)
    (h : SweepNaturalResources p d M) : 4≤M := by have hc:=h.cells;omega

theorem SweepNaturalResources.split (p : Controls) (d : SweepData) (M m : ℕ)
    (h : SweepNaturalResources p d M) (hm : m≤d.n)
    (horizontal : Bool) (cut : ℝ) :
    SplitNaturalResources
      {m:=m,input:=d.compact,basis:=d.localBasis,work:=d.workspace,count:=p.newtonCount,
       width:=p.wordWidth,terms:=p.seriesCount,ell:=p.ell,cap:=p.entryCap,
       horizontal:=horizontal,cut:=cut,R:=p.magnitude} M := by
  have square:=Nat.mul_le_mul hm hm
  have shiftedSquare:=Nat.pow_le_pow_left (show m+1≤d.n+1 by omega) 2
  refine ⟨h.literals,?_,?_,h.words,h.series⟩
  · have room:=h.workspace
    dsimp only [LocalSplitWorkspace.envelope] at room ⊢
    nlinarith
  · have room:=h.reserve
    dsimp only
    omega

theorem SweepNaturalResources.cells_at_parent (p : Controls) (d : SweepData) (M start : ℕ)
    (h : SweepNaturalResources p d M) (hstart : start<d.n) : d.cells+4*start+3≤M := by
  have room:=h.cells
  omega

theorem SweepNaturalResources.identity_room (p : Controls) (d : SweepData) (M m : ℕ)
    (h : SweepNaturalResources p d M) (hm : m≤d.n) :
    2*m*m≤M ∧ 2*(m+1)≤M ∧ d.localBasis+(m+1)*2*m≤M := by
  have square:=Nat.mul_le_mul hm hm
  have room:=h.localBasis
  constructor
  · nlinarith
  constructor
  · omega
  · nlinarith

#print axioms SweepNaturalResources.four
#print axioms SweepNaturalResources.split
#print axioms SweepNaturalResources.cells_at_parent
#print axioms SweepNaturalResources.identity_room
end SchurFormal.BFSLevelVM
