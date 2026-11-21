module
public import Schur.BFSRankPhaseTrace
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem nontrivial_cuts_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 126 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<48 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
  let a := firstCutSetupAfter k s
  have hA := firstCutSetup_steps k A tape s hpc hs hz h1 h2
  have haCore := firstCutSetup_block_core k s
  have haZero : a.naturals 30=0 := (haCore 30 (by change BlockCoreRegister 30; norm_num [BlockCoreRegister])).trans hz
  have haOne : a.naturals 31=1 := (haCore 31 (by change BlockCoreRegister 31; norm_num [BlockCoreRegister])).trans h1
  have haTwo : a.naturals 29=2 := (haCore 29 (by change BlockCoreRegister 29; norm_num [BlockCoreRegister])).trans h2
  have haHor : a.naturals 22=if horizontal then 1 else 0 :=
    (haCore 22 (by change BlockCoreRegister 22; norm_num [BlockCoreRegister])).trans hh
  have haLower : a.naturals 36=if true then 1 else 0 := by simp [a,firstCutSetupAfter,Fin.ext_iff]
  let b := runFrom (levelProgram k) A tape a 14
  obtain ⟨hbPC,hbStatus,hbMemory,hbPrecision,hbBits,hbNat,hbCounter,hbReals⟩ :=
    endpoint_phase_steps k A tape a horizontal true rfl hs haHor haLower haZero haOne haTwo
  have hbCore : BlockCoreFrame k s b :=
    BlockCoreFrame_trans k s a b haCore (blockCoreFrame_of_call k a b hbNat)
  have hbZero : b.naturals 30=0 := (hbCore 30 (by change BlockCoreRegister 30; norm_num [BlockCoreRegister])).trans hz
  have hbOne : b.naturals 31=1 := (hbCore 31 (by change BlockCoreRegister 31; norm_num [BlockCoreRegister])).trans h1
  have hbTwo : b.naturals 29=2 := (hbCore 29 (by change BlockCoreRegister 29; norm_num [BlockCoreRegister])).trans h2
  have hbPhase : b.naturals 25=1 := by
    rw [hbNat 25 (Or.inl (by change (25:ℕ)<32; decide))]
    simp [a,firstCutSetupAfter,Fin.ext_iff]
  let c : MachineState (levelProgram k) := {b with pc:=controlLabel k 145 (by decide)}
  have hC := cut_first_dispatch k A tape b hbPC hbStatus hbZero hbOne hbPhase
  let d := secondCutSetupAfter k c
  have hD := secondCutSetup_steps k A tape c rfl hbStatus hbZero hbOne hbTwo
  have hdCore : BlockCoreFrame k s d :=
    BlockCoreFrame_trans k s c d hbCore (secondCutSetup_block_core k c)
  have hdZero : d.naturals 30=0 := (hdCore 30 (by change BlockCoreRegister 30; norm_num [BlockCoreRegister])).trans hz
  have hdOne : d.naturals 31=1 := (hdCore 31 (by change BlockCoreRegister 31; norm_num [BlockCoreRegister])).trans h1
  have hdTwo : d.naturals 29=2 := (hdCore 29 (by change BlockCoreRegister 29; norm_num [BlockCoreRegister])).trans h2
  have hdHor : d.naturals 22=if horizontal then 1 else 0 :=
    (hdCore 22 (by change BlockCoreRegister 22; norm_num [BlockCoreRegister])).trans hh
  have hdLower : d.naturals 36=if false then 1 else 0 := by simp [d,secondCutSetupAfter,Fin.ext_iff]
  let e := runFrom (levelProgram k) A tape d 14
  obtain ⟨hePC,heStatus,heMemory,hePrecision,heBits,heNat,heCounter,heReals⟩ :=
    endpoint_phase_steps k A tape d horizontal false rfl hbStatus hdHor hdLower hdZero hdOne hdTwo
  have heCore : BlockCoreFrame k s e :=
    BlockCoreFrame_trans k s d e hdCore (blockCoreFrame_of_call k d e heNat)
  have heZero : e.naturals 30=0 := (heCore 30 (by change BlockCoreRegister 30; norm_num [BlockCoreRegister])).trans hz
  have heOne : e.naturals 31=1 := (heCore 31 (by change BlockCoreRegister 31; norm_num [BlockCoreRegister])).trans h1
  have heTwo : e.naturals 29=2 := (heCore 29 (by change BlockCoreRegister 29; norm_num [BlockCoreRegister])).trans h2
  have hePhase : e.naturals 25=2 := by
    rw [heNat 25 (Or.inl (by change (25:ℕ)<32; decide))]
    simp [d,secondCutSetupAfter,Fin.ext_iff]
  let f : MachineState (levelProgram k) := {e with pc:=controlLabel k 148 (by decide)}
  have hF := cut_second_dispatch k A tape e hePC heStatus heZero heOne hePhase
  let g := runFrom (levelProgram k) A tape f 7
  obtain ⟨hgPC,hgStatus,hgMemory,hgPrecision,hgBits,hgNat,hgCounter,hgReals⟩ :=
    marker_phase_steps k A tape f rfl heStatus heZero heOne heTwo
  have hgCore : BlockCoreFrame k s g :=
    BlockCoreFrame_trans k s f g heCore (blockCoreFrame_of_call k f g (fun r hr=>
      hgNat r (by rcases hr with hr|hr; exact Or.inl hr; exact Or.inr (by omega))))
  have hgZero : g.naturals 30=0 := (hgCore 30 (by change BlockCoreRegister 30; norm_num [BlockCoreRegister])).trans hz
  have hgOne : g.naturals 31=1 := (hgCore 31 (by change BlockCoreRegister 31; norm_num [BlockCoreRegister])).trans h1
  have hgTwo : g.naturals 29=2 := (hgCore 29 (by change BlockCoreRegister 29; norm_num [BlockCoreRegister])).trans h2
  let h := incrementCountAfter k g
  have hH := incrementCount_steps k A tape g hgPC hgStatus hgZero hgOne hgTwo
  have hhZero : h.naturals 30=0 := by simpa [h,incrementCountAfter,Fin.ext_iff] using hgZero
  have hhOne : h.naturals 31=1 := by simpa [h,incrementCountAfter,Fin.ext_iff] using hgOne
  have hhTwo : h.naturals 29=2 := by simpa [h,incrementCountAfter,Fin.ext_iff] using hgTwo
  have hAdvance := advance_steps k A tape h rfl hgStatus hhZero hhOne hhTwo
  have safeH:=advance_no_hook k hook hookBound A tape h rfl hgStatus hhZero hhOne hhTwo
  have safeG : ∀i, i<3 → (runFrom (levelProgram k) A tape g i).pc≠hook := by
    apply noHook_append A tape g hook 1 2
      (increment_count_no_hook k hook hookBound A tape g hgPC hgStatus hgZero hgOne hgTwo)
    rw [hH]
    exact safeH
  have safeF:=noHook_append A tape f hook 7 3
    (marker_phase_no_hook k hook hookBound A tape f rfl heStatus heZero heOne heTwo) safeG
  have safeE : ∀i, i<12 → (runFrom (levelProgram k) A tape e i).pc≠hook := by
    apply noHook_append A tape e hook 2 10
      (cut_dispatch_no_hook k hook hookBound A tape e hePC heStatus heZero heOne heTwo)
    rw [hF]
    exact safeF
  have safeD:=noHook_append A tape d hook 14 12
    (endpoint_phase_no_hook k hook hookBound A tape d horizontal false rfl hbStatus
      hdHor hdLower hdZero hdOne hdTwo) safeE
  have safeC : ∀i, i<29 → (runFrom (levelProgram k) A tape c i).pc≠hook := by
    apply noHook_append A tape c hook 3 26
      (second_cut_setup_no_hook k hook hookBound A tape c rfl hbStatus hbZero hbOne hbTwo)
    rw [hD]
    exact safeD
  have safeB : ∀i, i<31 → (runFrom (levelProgram k) A tape b i).pc≠hook := by
    apply noHook_append A tape b hook 2 29
      (cut_dispatch_no_hook k hook hookBound A tape b hbPC hbStatus hbZero hbOne hbTwo)
    rw [hC]
    exact safeC
  have safeA:=noHook_append A tape a hook 14 31
    (endpoint_phase_no_hook k hook hookBound A tape a horizontal true rfl hs
      haHor haLower haZero haOne haTwo) safeB
  apply noHook_append A tape s hook 3 45
    (first_cut_setup_no_hook k hook hookBound A tape s hpc hs hz h1 h2)
  rw [hA]
  exact safeA

theorem trivial_cut_no_hook {n cap : ℕ}
    (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200 ≤ hook.val)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0) (hphase : s.naturals 25=0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i, i<17 → (runFrom (levelProgram k) A tape s i).pc≠hook := by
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
  have safeAdvance:=advance_no_hook k hook hookBound A tape resumed rfl hStatus hZero hOne hTwo
  have safeDispatch:=cut_dispatch_no_hook k hook hookBound A tape middle hPC hStatus hZero hOne hTwo
  have safeTail : ∀i, i<3 → (runFrom (levelProgram k) A tape middle i).pc≠hook := by
    apply noHook_append A tape middle hook 1 2
      (fun i hi=>safeDispatch i (by omega))
    rw [hDispatch]
    exact safeAdvance
  exact noHook_append A tape s hook 14 3
    (endpoint_phase_no_hook k hook hookBound A tape s horizontal lower hpc hs hh hl hz h1 h2)
    safeTail

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
