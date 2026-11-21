module
public import Schur.BFSLevelCopyReturn
public import Schur.BFSLevelCounterFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The old cell is copied to the new child leader before either endpoint is changed. -/
theorem cells_to_first_cut {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 110 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let c := CellStorage.cellCopyConfig (s.naturals 13) (s.naturals 3) (s.naturals 3+s.naturals 6)
    let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (cellCopySetupAfter k s)
    let f := runFrom (levelProgram k) A tape s 68
    f.pc=controlLabel k 126 (by decide) ∧ f.status=.running ∧
      f.memory=(CopyVM.copyAfter u c).memory ∧ f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),
        (r.val<32 ∨ 52≤r.val) → r≠24 → f.naturals r=s.naturals r) ∧
      (∀r : Fin (levelProgram k).realRegisters,r.val<16 ∨ 18≤r.val → f.reals r=s.reals r) ∧
      CounterFrame k s f := by
  dsimp only
  let c := CellStorage.cellCopyConfig (s.naturals 13) (s.naturals 3) (s.naturals 3+s.naturals 6)
  let first := cellCopySetupAfter k s
  let u := projectState (copyEmbedding k).toRegisterEmbedding 0 first
  let T := 50
  let middle := runFrom (levelProgram k) A tape first T
  have hSetup := cellCopySetup_steps k A tape s hpc hs hz h1 h2
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNat,hReal⟩ :=
    level_copy_return_data k A tape first c rfl (cellCopySetup_copy_inputs k s hs)
  change middle.pc=controlLabel k 190 (by decide) at hPC
  change middle.status=.running at hStatus
  change ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 52≤r.val →
    middle.naturals r=first.naturals r at hNat
  have hFirstNat : ∀r : Fin ((levelProgram k).extraNaturals+3),
      (r.val<32 ∨ 52≤r.val) → r≠24 → first.naturals r=s.naturals r := by
    intro r hr h24
    have hNe : ∀i : Fin ((levelProgram k).extraNaturals+3),32 ≤ i.val → i.val<52 → r≠i := by
      intro i hi hj heq
      subst r
      rcases hr with hr|hr <;> omega
    have h32 : r≠32 := hNe 32 (by change (32:ℕ)≤32; decide) (by change (32:ℕ)<52; decide)
    have h35 : r≠35 := hNe 35 (by change (32:ℕ)≤35; decide) (by change (35:ℕ)<52; decide)
    have h36 : r≠36 := hNe 36 (by change (32:ℕ)≤36; decide) (by change (36:ℕ)<52; decide)
    have h37 : r≠37 := hNe 37 (by change (32:ℕ)≤37; decide) (by change (37:ℕ)<52; decide)
    have h38 : r≠38 := hNe 38 (by change (32:ℕ)≤38; decide) (by change (38:ℕ)<52; decide)
    have h39 : r≠39 := hNe 39 (by change (32:ℕ)≤39; decide) (by change (39:ℕ)<52; decide)
    have h40 : r≠40 := hNe 40 (by change (32:ℕ)≤40; decide) (by change (40:ℕ)<52; decide)
    have h41 : r≠41 := hNe 41 (by change (32:ℕ)≤41; decide) (by change (41:ℕ)<52; decide)
    have h42 : r≠42 := hNe 42 (by change (32:ℕ)≤42; decide) (by change (42:ℕ)<52; decide)
    have h43 : r≠43 := hNe 43 (by change (32:ℕ)≤43; decide) (by change (43:ℕ)<52; decide)
    have h44 : r≠44 := hNe 44 (by change (32:ℕ)≤44; decide) (by change (44:ℕ)<52; decide)
    simp [first,cellCopySetupAfter,Function.update_apply,h24,h32,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44]
  have hZero : middle.naturals 30=0 := by
    rw [hNat 30 (Or.inl (by change (30:ℕ)<32; decide))]
    exact (hFirstNat 30 (Or.inl (by change (30:ℕ)<32; decide)) (by intro heq; have hv:=congrArg Fin.val heq; change (30:ℕ)=24 at hv; omega)).trans hz
  have hOne : middle.naturals 31=1 := by
    rw [hNat 31 (Or.inl (by change (31:ℕ)<32; decide))]
    exact (hFirstNat 31 (Or.inl (by change (31:ℕ)<32; decide)) (by intro heq; have hv:=congrArg Fin.val heq; change (31:ℕ)=24 at hv; omega)).trans h1
  have hPhase : middle.naturals 24=2 := by
    rw [hNat 24 (Or.inl (by change (24:ℕ)<32; decide))]
    simp [first,cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  have hFinish := copy_cells_dispatch k A tape middle hPC hStatus hZero hOne hPhase
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 126 (by decide)}
  have hRun : runFrom (levelProgram k) A tape s 68=final := by
    have htime : 68=16+T+2 := rfl
    rw [htime,runFrom_add,runFrom_add,hSetup,hFinish]
  rw [hRun]
  refine ⟨rfl,hStatus,hMemory,hPrecision,hBits,?_,?_,?_⟩
  · intro r hr h24
    exact (hNat r hr).trans (hFirstNat r hr h24)
  · intro r hr
    exact hReal r hr
  · exact ⟨(hNat 58 (Or.inr (by change (52:ℕ)≤58; decide))).trans
        (hFirstNat 58 (Or.inr (by change (52:ℕ)≤58; decide)) (by intro heq; have hv:=congrArg Fin.val heq; change (58:ℕ)=24 at hv; omega)),
      (hNat 59 (Or.inr (by change (52:ℕ)≤59; decide))).trans
        (hFirstNat 59 (Or.inr (by change (52:ℕ)≤59; decide)) (by intro heq; have hv:=congrArg Fin.val heq; change (59:ℕ)=24 at hv; omega))⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
