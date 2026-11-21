module
public import Schur.BFSSweepContext
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def FixedSweepNatural (r : ℕ) : Prop :=
  r<3 ∨ (9 ≤ r ∧ r<24) ∨ r=26 ∨ r=29 ∨ r=30 ∨ r=31 ∨ (52 ≤ r ∧ r<64)

@[expose] def FixedSweepReal (r : ℕ) : Prop := r=4 ∨ (8 ≤ r ∧ r<15)

/-- The mutable parent/rank/count registers are excluded deliberately.
This frame is proved by actual phase and subroutine composition. -/
structure SweepControlFrame (k : LocalSplitKernel) (s t : MachineState (levelProgram k)) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  naturals : ∀ r, FixedSweepNatural r.val → t.naturals r=s.naturals r
  reals : ∀ r, FixedSweepReal r.val → t.reals r=s.reals r

theorem SweepControlFrame.trans (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (h : SweepControlFrame k s t) (g : SweepControlFrame k t u) : SweepControlFrame k s u :=
  ⟨g.status,g.precision.trans h.precision,
    fun r hr => (g.naturals r hr).trans (h.naturals r hr),
    fun r hr => (g.reals r hr).trans (h.reals r hr)⟩

theorem SweepControlFrame.counters (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (h : SweepControlFrame k s t) : CounterFrame k s t :=
  ⟨h.naturals 58 (by change FixedSweepNatural 58;norm_num [FixedSweepNatural]),
    h.naturals 59 (by change FixedSweepNatural 59;norm_num [FixedSweepNatural])⟩

theorem sweep_control_frame_of_bounds (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (hs : t.status=.running) (hp : t.precision=s.precision)
    (hn : ∀ r : Fin ((levelProgram k).extraNaturals+3),
      (r.val<32 ∨ 52 ≤ r.val) → r.val<64 → r≠3 → r≠8 → r≠24 → r≠25 →
        t.naturals r=s.naturals r)
    (hr : ∀ r : Fin (levelProgram k).realRegisters,
      (r.val=4 ∨ 6 ≤ r.val) → r.val<32 → t.reals r=s.reals r) :
    SweepControlFrame k s t := by
  refine ⟨hs,hp,?_,?_⟩
  · intro r h
    dsimp only [FixedSweepNatural] at h
    apply hn r (by omega) (by omega)
    · intro heq;have hv:=congrArg Fin.val heq;change r.val=3 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change r.val=8 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change r.val=24 at hv;omega
    · intro heq;have hv:=congrArg Fin.val heq;change r.val=25 at hv;omega
  · intro r h
    dsimp only [FixedSweepReal] at h
    exact hr r (by omega) (by omega)

theorem SweepContext.control_frame (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (p : Controls) (d : SweepData) (horizontal : Bool) (h : SweepContext k s p d horizontal)
    (f : SweepControlFrame k s t) : SweepContext k t p d horizontal := by
  have n0 := f.naturals 0 (by change FixedSweepNatural 0;norm_num [FixedSweepNatural])
  have n9 := f.naturals 9 (by change FixedSweepNatural 9;norm_num [FixedSweepNatural])
  have n10 := f.naturals 10 (by change FixedSweepNatural 10;norm_num [FixedSweepNatural])
  have n11 := f.naturals 11 (by change FixedSweepNatural 11;norm_num [FixedSweepNatural])
  have n12 := f.naturals 12 (by change FixedSweepNatural 12;norm_num [FixedSweepNatural])
  have n13 := f.naturals 13 (by change FixedSweepNatural 13;norm_num [FixedSweepNatural])
  have n14 := f.naturals 14 (by change FixedSweepNatural 14;norm_num [FixedSweepNatural])
  have n15 := f.naturals 15 (by change FixedSweepNatural 15;norm_num [FixedSweepNatural])
  have n16 := f.naturals 16 (by change FixedSweepNatural 16;norm_num [FixedSweepNatural])
  have n17 := f.naturals 17 (by change FixedSweepNatural 17;norm_num [FixedSweepNatural])
  have n18 := f.naturals 18 (by change FixedSweepNatural 18;norm_num [FixedSweepNatural])
  have n19 := f.naturals 19 (by change FixedSweepNatural 19;norm_num [FixedSweepNatural])
  have n20 := f.naturals 20 (by change FixedSweepNatural 20;norm_num [FixedSweepNatural])
  have n21 := f.naturals 21 (by change FixedSweepNatural 21;norm_num [FixedSweepNatural])
  have n22 := f.naturals 22 (by change FixedSweepNatural 22;norm_num [FixedSweepNatural])
  have n23 := f.naturals 23 (by change FixedSweepNatural 23;norm_num [FixedSweepNatural])
  have n26 := f.naturals 26 (by change FixedSweepNatural 26;norm_num [FixedSweepNatural])
  have n29 := f.naturals 29 (by change FixedSweepNatural 29;norm_num [FixedSweepNatural])
  have n30 := f.naturals 30 (by change FixedSweepNatural 30;norm_num [FixedSweepNatural])
  have n31 := f.naturals 31 (by change FixedSweepNatural 31;norm_num [FixedSweepNatural])
  have n52 := f.naturals 52 (by change FixedSweepNatural 52;norm_num [FixedSweepNatural])
  have n53 := f.naturals 53 (by change FixedSweepNatural 53;norm_num [FixedSweepNatural])
  have n54 := f.naturals 54 (by change FixedSweepNatural 54;norm_num [FixedSweepNatural])
  have n55 := f.naturals 55 (by change FixedSweepNatural 55;norm_num [FixedSweepNatural])
  have n56 := f.naturals 56 (by change FixedSweepNatural 56;norm_num [FixedSweepNatural])
  have realEq (r : Fin (levelProgram k).realRegisters) (hr : FixedSweepReal r.val) :
      realValue (t.reals r)=realValue (s.reals r) := congrArg realValue (f.reals r hr)
  have r4 := realEq 4 (by change FixedSweepReal 4;norm_num [FixedSweepReal])
  have r8 := realEq 8 (by change FixedSweepReal 8;norm_num [FixedSweepReal])
  have r9 := realEq 9 (by change FixedSweepReal 9;norm_num [FixedSweepReal])
  have r10 := realEq 10 (by change FixedSweepReal 10;norm_num [FixedSweepReal])
  have r11 := realEq 11 (by change FixedSweepReal 11;norm_num [FixedSweepReal])
  have r12 := realEq 12 (by change FixedSweepReal 12;norm_num [FixedSweepReal])
  have r14 := realEq 14 (by change FixedSweepReal 14;norm_num [FixedSweepReal])
  have suffix : SuffixContext k t p.b d.toSuffixData :=
    ⟨f.status,f.precision.trans h.precision,n0.trans h.order,n9.trans h.schur,n10.trans h.frame,
      n11.trans h.markers,n26.trans h.scratch,n52.trans h.left,n53.trans h.raw,n54.trans h.basis,
      n55.trans h.newBasis,n56.trans h.adjoint,n30.trans h.zero,n31.trans h.one,n29.trans h.two,
      n23.trans h.flag,r14.trans h.lower,r10.trans h.upper⟩
  exact ⟨suffix,n12.trans h.snapshot,n13.trans h.cells,n14.trans h.compact,n15.trans h.localBasis,
    n16.trans h.workspace,n17.trans h.entryCap,n18.trans h.count,n19.trans h.width,n20.trans h.terms,
    n21.trans h.ell,n22.trans h.horizontal,r4.trans h.realTwo,r8.trans h.realZero,r9.trans h.realOne,
    r11.trans h.logTwo,r12.trans h.pi,h.magnitude⟩

end SchurFormal.BFSLevelVM
