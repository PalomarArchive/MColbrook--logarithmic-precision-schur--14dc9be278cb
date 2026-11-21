module
public import Schur.BFSLevelFrameCopy
public import Schur.BFSGenericCopyTrace
public import Schur.BFSLevelCounterFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The computed local basis is copied into its diagonal frame block before rank dispatch. -/
theorem frame_copy_no_hook (k:LocalSplitKernel) (hook:Fin ((levelProgram k).extraLabels+1))
    (hookBound:1200≤hook.val) {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 90 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i,i<(20*s.naturals 5+4)*s.naturals 5+19→
      (runFrom (levelProgram k) A tape s i).pc≠hook := by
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
  have noSetup:∀i,i<11→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hpc,hs,hz,h1,h2,naturalOperation,Fin.ext_iff] <;>omega
  have noCopy:=level_copy_no_hook k hook hookBound A tape first c rfl (frameSetup_copy_inputs k s hs)
  have noDispatch:∀i,i<2→(runFrom (levelProgram k) A tape middle i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hPC,hStatus,hZero,hOne,hPhase,Fin.ext_iff] <;>omega
  have ab:=noHook_append A tape s (hook:Fin ((levelProgram k).extraLabels+1)) 11 T noSetup (by rw [hSetup];exact noCopy)
  have abc:=noHook_append A tape s (hook:Fin ((levelProgram k).extraLabels+1)) (11+T) 2 ab (by rw [runFrom_add,hSetup];exact noDispatch)
  have time:(20*m+4)*m+19=11+T+2:=by dsimp [T];omega
  rw [time]
  exact abc

theorem frame_copy_no_descriptor {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState actualLevelProgram)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 90 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i,i<(20*s.naturals 5+4)*s.naturals 5+19→
      (runFrom actualLevelProgram A tape s i).pc≠4419 := by
  exact frame_copy_no_hook actualLocalSplitKernel 4419
    (by change 1200≤4419;decide) A tape s hpc hs hz h1 h2

#print axioms frame_copy_no_hook
#print axioms frame_copy_no_descriptor
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
