module
public import Schur.BFSLevelCellCalls
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem endpoint_phase_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 140 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let f := runFrom (levelProgram k) A tape s 14
    f.pc=controlLabel k 143 (by decide) ∧ f.status=.running ∧
      f.memory=CellStorage.bisectStoredCell s.memory (s.naturals 13) (s.naturals 38)
        horizontal lower (s.reals 5) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val →
        f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
  let first := endpointSetupAfter k s
  have hSetup := endpointSetup_steps k A tape s hpc hs hz h1 h2
  have hh' : first.naturals 35=if horizontal then 1 else 0 := by
    simpa [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff] using hh
  have hl' : first.naturals 36=if lower then 1 else 0 := by
    simpa [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff] using hl
  have hb' : first.naturals 37=s.naturals 13 := by simp [first,endpointSetupAfter]
  have hn' : first.naturals 38=s.naturals 38 := by simp [first,endpointSetupAfter,Fin.ext_iff]
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNat,hCounter,hReals⟩ :=
    level_endpoint_call k A tape first (s.naturals 13) (s.naturals 38) horizontal lower
      rfl hs hh' hl' hb' hn'
  have hRun : runFrom (levelProgram k) A tape s 14=
      runFrom (levelProgram k) A tape first 11 := by
    change runFrom (levelProgram k) A tape s (3+11)=_
    rw [runFrom_add,hSetup]
  rw [hRun]
  have hFirstNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val →
      first.naturals r=s.naturals r := by
    intro r hr
    simp [first,endpointSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  refine ⟨hPC,hStatus,hMemory,hPrecision,hBits,?_,?_,hReals⟩
  · intro r hr
    exact (hNat r hr).trans (hFirstNat r hr)
  · exact CounterFrame_trans k s first _ (endpointSetup_counter_frame k s) hCounter

theorem marker_phase_steps {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k 148 (by decide)) (hs : s.status=.running)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let f := runFrom (levelProgram k) A tape s 7
    f.pc=controlLabel k 151 (by decide) ∧ f.status=.running ∧
      f.memory=Function.update s.memory (s.naturals 11+s.naturals 3+s.naturals 6) (s.reals 9) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 39≤r.val →
        f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
  let first := markerSetupAfter k s
  have hSetup := markerSetup_steps k A tape s hpc hs hz h1 h2
  have hb' : first.naturals 35=s.naturals 11 := by simp [first,markerSetupAfter,Fin.ext_iff]
  have hs' : first.naturals 36=s.naturals 3 := by simp [first,markerSetupAfter,Fin.ext_iff]
  have hr' : first.naturals 37=s.naturals 6 := by simp [first,markerSetupAfter]
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNat,hCounter,hReals⟩ :=
    level_marker_call k A tape first (s.naturals 11) (s.naturals 3) (s.naturals 6)
      rfl hs hb' hs' hr'
  have hRun : runFrom (levelProgram k) A tape s 7=
      runFrom (levelProgram k) A tape first 4 := by
    change runFrom (levelProgram k) A tape s (3+4)=_
    rw [runFrom_add,hSetup]
  rw [hRun]
  have hFirstNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 39≤r.val →
      first.naturals r=s.naturals r := by
    intro r hr
    simp [first,markerSetupAfter,Function.update_apply,Fin.ext_iff]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  refine ⟨hPC,hStatus,hMemory,hPrecision,hBits,?_,?_,hReals⟩
  · intro r hr
    exact (hNat r hr).trans (hFirstNat r hr)
  · exact CounterFrame_trans k s first _ (markerSetup_counter_frame k s) hCounter

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
