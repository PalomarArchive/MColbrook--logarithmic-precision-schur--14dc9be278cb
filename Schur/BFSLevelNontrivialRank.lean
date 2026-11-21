module
public import Schur.BFSLevelCellCopy
public import Schur.BFSLevelNontrivialCuts
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- A nontrivial rank copies the old cell, bisects both children, inserts the marker and advances. -/
theorem nontrivial_rank_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : 0<s.naturals 6) (hfull : s.naturals 6<s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let entered : MachineState (levelProgram k) := {s with pc:=controlLabel k 110 (by decide)}
    let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (cellCopySetupAfter k entered)
    let c := CellStorage.cellCopyConfig (s.naturals 13) (s.naturals 3) (s.naturals 3+s.naturals 6)
    let m₀ := (CopyVM.copyAfter u c).memory
    let m₁ := CellStorage.bisectStoredCell m₀ (s.naturals 13) (s.naturals 3) horizontal true (s.reals 5)
    let m₂ := CellStorage.bisectStoredCell m₁ (s.naturals 13) (s.naturals 3+s.naturals 6)
      horizontal false (s.reals 5)
    let f := runFrom (levelProgram k) A tape s 118
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.memory=Function.update m₂ (s.naturals 11+s.naturals 3+s.naturals 6) (s.reals 9) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 4 ∧ f.naturals 8=s.naturals 8+1 ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<24 → r≠3 → r≠8 →
        f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧
      ∀r : Fin (levelProgram k).realRegisters,r.val<16 ∨ 18≤r.val → f.reals r=s.reals r := by
  dsimp only
  let entered : MachineState (levelProgram k) := {s with pc:=controlLabel k 110 (by decide)}
  have hBranch := nontrivial_rank_cut_steps k A tape s hpc hs hz (by omega) (by omega)
  let middle := runFrom (levelProgram k) A tape entered 68
  obtain ⟨hmPC,hmStatus,hmMemory,hmPrecision,hmBits,hmNat,hmReal,hmCounter⟩ :=
    cells_to_first_cut k A tape entered rfl hs hz h1 h2
  have hN (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<24) :
      middle.naturals r=s.naturals r :=
    hmNat r (Or.inl (by omega)) (by
      intro heq
      have hv := congrArg Fin.val heq
      change r.val=24 at hv
      omega)
  have hZero : middle.naturals 30=0 := by
    rw [hmNat 30 (Or.inl (by change (30:ℕ)<32; decide)) (by
      intro heq; have hv:=congrArg Fin.val heq; change (30:ℕ)=24 at hv; omega)]
    exact hz
  have hOne : middle.naturals 31=1 := by
    rw [hmNat 31 (Or.inl (by change (31:ℕ)<32; decide)) (by
      intro heq; have hv:=congrArg Fin.val heq; change (31:ℕ)=24 at hv; omega)]
    exact h1
  have hTwo : middle.naturals 29=2 := by
    rw [hmNat 29 (Or.inl (by change (29:ℕ)<32; decide)) (by
      intro heq; have hv:=congrArg Fin.val heq; change (29:ℕ)=24 at hv; omega)]
    exact h2
  have hHor : middle.naturals 22=if horizontal then 1 else 0 :=
    (hN 22 (by change (22:ℕ)<24; decide)).trans hh
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hStart,hCount,hNat,hCounter,hReal⟩ :=
    nontrivial_cuts_return k A tape middle horizontal hmPC hmStatus hHor hZero hOne hTwo
  have hRun : runFrom (levelProgram k) A tape s 118=
      runFrom (levelProgram k) A tape middle 48 := by
    change runFrom (levelProgram k) A tape s (2+68+48)=_
    rw [runFrom_add,runFrom_add,hBranch]
  rw [hRun]
  refine ⟨hPC,hStatus,?_,hPrecision.trans hmPrecision,hBits.trans hmBits,?_,?_,?_,?_,?_⟩
  · rw [hN 13 (by change (13:ℕ)<24; decide),hN 3 (by change (3:ℕ)<24; decide),
      hN 6 (by change (6:ℕ)<24; decide),hN 11 (by change (11:ℕ)<24; decide),
      hmReal 5 (Or.inl (by change (5:ℕ)<16; decide)),
      hmReal 9 (Or.inl (by change (9:ℕ)<16; decide)),hmMemory] at hMemory
    exact hMemory
  · exact hStart.trans (hN 4 (by change (4:ℕ)<24; decide))
  · rw [hN 8 (by change (8:ℕ)<24; decide)] at hCount
    exact hCount
  · intro r hr h3 h8
    exact (hNat r hr h3 h8).trans (hN r hr)
  · exact CounterFrame_trans k s middle _ hmCounter hCounter
  · intro r hr
    exact (congrFun hReal r).trans (hmReal r hr)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
