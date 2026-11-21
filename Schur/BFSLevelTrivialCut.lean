module
public import Schur.BFSLevelCellPhases
public import Schur.BFSLevelCutDispatch
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- A trivial-rank cell cut returns to the next old parent without inserting a marker. -/
theorem trivial_cut_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0) (hphase : s.naturals 25=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let f := runFrom (levelProgram k) A tape s 17
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.memory=CellStorage.bisectStoredCell s.memory (s.naturals 13) (s.naturals 38)
        horizontal lower (s.reals 5) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.naturals 3=s.naturals 4 ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),(r.val<32 ∨ 43≤r.val) → r≠3 →
        f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
  let middle := runFrom (levelProgram k) A tape s 14
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNat,hCounter,hReals⟩ :=
    endpoint_phase_steps k A tape s horizontal lower hpc hs hh hl hz h1 h2
  have hZero : middle.naturals 30=0 := (hNat 30 (Or.inl (by change (30:ℕ)<32; decide))).trans hz
  have hOne : middle.naturals 31=1 := (hNat 31 (Or.inl (by change (31:ℕ)<32; decide))).trans h1
  have hTwo : middle.naturals 29=2 := (hNat 29 (Or.inl (by change (29:ℕ)<32; decide))).trans h2
  have hPhase : middle.naturals 25=0 := (hNat 25 (Or.inl (by change (25:ℕ)<32; decide))).trans hphase
  let resumed : MachineState (levelProgram k) := {middle with pc:=controlLabel k 26 (by decide)}
  have hDispatch := cut_trivial_dispatch k A tape middle hPC hStatus hZero hPhase
  have hAdvance := advance_steps k A tape resumed rfl hStatus hZero hOne hTwo
  have hRun : runFrom (levelProgram k) A tape s 17=advanceAfter k resumed := by
    change runFrom (levelProgram k) A tape s (14+1+2)=_
    rw [runFrom_add,runFrom_add,hDispatch,hAdvance]
  rw [hRun]
  refine ⟨rfl,hStatus,hMemory,hPrecision,hBits,?_,?_,?_,hReals⟩
  · exact hNat 4 (Or.inl (by change (4:ℕ)<32; decide))
  · intro r hr h3
    change Function.update middle.naturals 3 (middle.naturals 4) r=s.naturals r
    rw [Function.update_of_ne h3]
    exact hNat r hr
  · exact CounterFrame_trans k s resumed _ hCounter (advance_counter_frame k resumed)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
