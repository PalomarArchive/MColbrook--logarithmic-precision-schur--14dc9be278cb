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

/-- The computed local basis is copied into its diagonal frame block before rank dispatch. -/
theorem frame_to_cut {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let m := s.naturals 5
    let c := FrameStorage.frameCopyConfig (s.naturals 0) m (s.naturals 15) (s.naturals 10) (s.naturals 3)
    let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (frameSetupAfter k s)
    let f := runFrom (levelProgram k) A tape s ((20*m+4)*m+19)
    f.pc=controlLabel k 101 (by decide) ∧ f.status=.running ∧
      f.memory=(CopyVM.copyAfter u c).memory ∧ f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),
        (r.val<32 ∨ 52≤r.val) → r≠24 → f.naturals r=s.naturals r) ∧
      (∀r : Fin (levelProgram k).realRegisters,r.val<16 ∨ 18≤r.val → f.reals r=s.reals r) ∧
      CounterFrame k s f := by
  dsimp only
  let m := s.naturals 5
  let c := FrameStorage.frameCopyConfig (s.naturals 0) m (s.naturals 15) (s.naturals 10) (s.naturals 3)
  let first := frameSetupAfter k s
  let u := projectState (copyEmbedding k).toRegisterEmbedding 0 first
  let T := (20*m+4)*m+6
  let middle := runFrom (levelProgram k) A tape first T
  have hSetup := frameSetup_steps k A tape s hpc hs hz h1 h2
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNat,hReal⟩ :=
    level_copy_return_data k A tape first c rfl (frameSetup_copy_inputs k s hs)
  change middle.pc=controlLabel k 190 (by decide) at hPC
  change middle.status=.running at hStatus
  change ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 52≤r.val →
    middle.naturals r=first.naturals r at hNat
  have hFirstNat : ∀r : Fin ((levelProgram k).extraNaturals+3),
      (r.val<32 ∨ 52≤r.val) → r≠24 → first.naturals r=s.naturals r := by
    intro r hr h24
    simp [first,frameSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hZero : middle.naturals 30=0 := by
    rw [hNat 30 (Or.inl (by change (30:ℕ)<32; decide))]
    exact (hFirstNat 30 (Or.inl (by change (30:ℕ)<32; decide)) (by intro heq; have hv:=congrArg Fin.val heq; change (30:ℕ)=24 at hv; omega)).trans hz
  have hOne : middle.naturals 31=1 := by
    rw [hNat 31 (Or.inl (by change (31:ℕ)<32; decide))]
    exact (hFirstNat 31 (Or.inl (by change (31:ℕ)<32; decide)) (by intro heq; have hv:=congrArg Fin.val heq; change (31:ℕ)=24 at hv; omega)).trans h1
  have hPhase : middle.naturals 24=1 := by
    rw [hNat 24 (Or.inl (by change (24:ℕ)<32; decide))]
    simp [first,frameSetupAfter,Function.update_apply,Fin.ext_iff]
  have hFinish := copy_frame_dispatch k A tape middle hPC hStatus hZero hOne hPhase
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 101 (by decide)}
  have hRun : runFrom (levelProgram k) A tape s ((20*m+4)*m+19)=final := by
    have htime : (20*m+4)*m+19=11+T+2 := by dsimp [T]; omega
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
