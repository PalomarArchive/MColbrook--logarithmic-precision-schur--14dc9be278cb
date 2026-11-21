module
public import Schur.BFSSweepControlFrame
public import Schur.BFSSweepLayout
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def ProtectedSweepPrefix (d : SweepData) (a : ℕ) : Prop :=
  a<d.frame ∧a<d.cells ∧a<d.markers ∧a<d.compact ∧
    a<d.localBasis ∧a<d.workspace ∧a<d.scratch

/-- Transitive caller frame valid on both normal and exceptional parent returns. -/
structure AllPathParentFrame (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (d : SweepData) : Prop where
  precision : t.precision=s.precision
  naturals : ∀ r, FixedSweepNatural r.val → r ≠ 23 → t.naturals r = s.naturals r
  reals : ∀ r, FixedSweepReal r.val → t.reals r = s.reals r
  memory_live : ∀ i, i ≠ SweepBuffer.frame → i ≠ .cells → i ≠ .markers → ∀ a,
    InSweepBuffer d.buffers d.n i a → t.memory a = s.memory a
  memory_prefix : ∀a,ProtectedSweepPrefix d a→t.memory a=s.memory a

theorem AllPathParentFrame.refl (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (d : SweepData) : AllPathParentFrame k s s d :=
  ⟨rfl,fun _ _ _=>rfl,fun _ _=>rfl,fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩

theorem AllPathParentFrame.trans (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (d : SweepData) (h : AllPathParentFrame k s t d) (g : AllPathParentFrame k t u d) :
    AllPathParentFrame k s u d :=
  ⟨g.precision.trans h.precision,fun r hr he=>(g.naturals r hr he).trans (h.naturals r hr he),
    fun r hr=>(g.reals r hr).trans (h.reals r hr),
    fun i hi hc hm a ha=>(g.memory_live i hi hc hm a ha).trans (h.memory_live i hi hc hm a ha),
    fun a ha=>(g.memory_prefix a ha).trans (h.memory_prefix a ha)⟩

#print axioms AllPathParentFrame.refl
#print axioms AllPathParentFrame.trans
end SchurFormal.BFSLevelVM
