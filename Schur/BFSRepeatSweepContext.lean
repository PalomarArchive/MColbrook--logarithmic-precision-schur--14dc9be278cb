module
public import Schur.BFSSourceStateRetarget
public import Schur.BFSSourceRepeatRetarget
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

/-- Context part of SourceLevelState.retarget, reused without a source-value or
cell-geometry premise. -/
theorem SweepContext.retarget_horizontal
    (s t : MachineState actualLevelProgram) (p : Controls) (d : SweepData)
    (oldHorizontal newHorizontal : Bool) (c : SweepContext actualLocalSplitKernel s p d oldHorizontal)
    (hs : t.status=.running) (hp : t.precision=s.precision)
    (hn : ∀r,r≠22 → r≠58 → t.naturals r=s.naturals r)
    (hr : ∀r,t.reals r=s.reals r)
    (hh : t.naturals 22=if newHorizontal then 1 else 0) :
    SweepContext actualLocalSplitKernel t p d newHorizontal := by
  have nat (i : ℕ) (hi : i<256) (h22 : i≠22) (h58 : i≠58) :
      t.naturals ⟨i,hi⟩=s.naturals ⟨i,hi⟩ := by
    apply hn
    · intro eq;have hv:=congrArg Fin.val eq;change i=22 at hv;omega
    · intro eq;have hv:=congrArg Fin.val eq;change i=58 at hv;omega
  have real (i : Fin actualLevelProgram.realRegisters) :
      realValue (t.reals i)=realValue (s.reals i) := congrArg realValue (hr i)
  exact ⟨⟨hs,hp.trans c.precision,
    (nat 0 (by decide) (by decide) (by decide)).trans c.order,
    (nat 9 (by decide) (by decide) (by decide)).trans c.schur,
    (nat 10 (by decide) (by decide) (by decide)).trans c.frame,
    (nat 11 (by decide) (by decide) (by decide)).trans c.markers,
    (nat 26 (by decide) (by decide) (by decide)).trans c.scratch,
    (nat 52 (by decide) (by decide) (by decide)).trans c.left,
    (nat 53 (by decide) (by decide) (by decide)).trans c.raw,
    (nat 54 (by decide) (by decide) (by decide)).trans c.basis,
    (nat 55 (by decide) (by decide) (by decide)).trans c.newBasis,
    (nat 56 (by decide) (by decide) (by decide)).trans c.adjoint,
    (nat 30 (by decide) (by decide) (by decide)).trans c.zero,
    (nat 31 (by decide) (by decide) (by decide)).trans c.one,
    (nat 29 (by decide) (by decide) (by decide)).trans c.two,
    (nat 23 (by decide) (by decide) (by decide)).trans c.flag,
    (real 14).trans c.lower,(real 10).trans c.upper⟩,
    (nat 12 (by decide) (by decide) (by decide)).trans c.snapshot,
    (nat 13 (by decide) (by decide) (by decide)).trans c.cells,
    (nat 14 (by decide) (by decide) (by decide)).trans c.compact,
    (nat 15 (by decide) (by decide) (by decide)).trans c.localBasis,
    (nat 16 (by decide) (by decide) (by decide)).trans c.workspace,
    (nat 17 (by decide) (by decide) (by decide)).trans c.entryCap,
    (nat 18 (by decide) (by decide) (by decide)).trans c.count,
    (nat 19 (by decide) (by decide) (by decide)).trans c.width,
    (nat 20 (by decide) (by decide) (by decide)).trans c.terms,
    (nat 21 (by decide) (by decide) (by decide)).trans c.ell,hh,
    (real 4).trans c.realTwo,(real 8).trans c.realZero,(real 9).trans c.realOne,
    (real 11).trans c.logTwo,(real 12).trans c.pi,c.magnitude⟩

end SchurFormal.BFSLevelVM
