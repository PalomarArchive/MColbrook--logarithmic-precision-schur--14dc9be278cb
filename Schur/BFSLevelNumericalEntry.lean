module
public import Schur.BFSLevelMidpointFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Endpoint loading, the actual rounded midpoint and exact register transfers
establish the complete private numerical-call interface. -/
theorem cells_to_numerical_entry {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let a := cellLoadAfter k s
    let cut := (CellMidpointVM.midpointAfter
      (projectState (midpointEmbedding k).toRegisterEmbedding 0 a) b horizontal).reals 5
    let f := runFrom (levelProgram k) A tape s 38
    f.pc=controlLabel k 1200 (by decide) ∧ f.status=.running ∧
      f.precision=some b ∧ f.usedBits=s.usedBits ∧ CounterFrame k s f ∧
      f.naturals 192=s.naturals 5 ∧ f.naturals 193=s.naturals 14 ∧
      f.naturals 194=s.naturals 15 ∧ f.naturals 195=s.naturals 16 ∧
      f.naturals 199=s.naturals 7 ∧ f.naturals 200=s.naturals 17 ∧
      f.naturals 201=s.naturals 18 ∧ f.naturals 202=s.naturals 19 ∧
      f.naturals 203=s.naturals 20 ∧ f.naturals 204=s.naturals 21 ∧ f.naturals 207=s.naturals 22 ∧
      f.reals 160=cut ∧ f.reals 161=s.reals 10 ∧ f.reals 162=s.reals 11 ∧ f.reals 163=s.reals 12 := by
  dsimp only
  let a := cellLoadAfter k s
  let middle := runFrom (levelProgram k) A tape a 4
  let resumed : MachineState (levelProgram k) := {middle with pc:=controlLabel k 53 (by decide)}
  have hLoad := cellLoad_steps k A tape s hpc hs hz h1 h2
  have haHor : a.naturals 35=if horizontal then 1 else 0 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hh
  have haRealTwo : realValue (a.reals 4)=2 := by
    simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hrealTwo
  have haZero : a.naturals 30=0 := by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hz
  have haOne : a.naturals 31=1 := by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using h1
  have haTwo : a.naturals 29=2 := by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using h2
  obtain ⟨hMiddlePC,hMiddleStatus,hMiddleMem,hMiddlePrec,hMiddleBits,hMiddleNat,hMiddleReal,hMiddleCut⟩ :=
    level_midpoint_frame k A tape a b horizontal rfl hs hb haHor haRealTwo
  obtain ⟨hEntry,hCounter,hCut⟩ :=
    midpoint_to_numerical k A tape a b horizontal rfl hs hb haHor haRealTwo haZero haOne haTwo
  have hRun : runFrom (levelProgram k) A tape s 38=numericalSetupAfter k resumed := by
    change runFrom (levelProgram k) A tape s (12+26)=_
    rw [runFrom_add,hLoad,hEntry]
  have hLow (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32) :
      middle.naturals r=s.naturals r := by
    rw [hMiddleNat r (Or.inl hr)]
    have h32 : r≠32 := by intro heq; subst r; change (32:ℕ)<32 at hr; omega
    have h35 : r≠35 := by intro heq; subst r; change (35:ℕ)<32 at hr; omega
    simp [a,cellLoadAfter,Function.update_apply,h32,h35]
  have hR10 : middle.reals 10=s.reals 10 := by
    rw [hMiddleReal 10 (by intro heq; have hv:=congrArg Fin.val heq; change (10:ℕ)=5 at hv; omega)]
    simp [a,cellLoadAfter,Function.update_apply,Fin.ext_iff]
  have hR11 : middle.reals 11=s.reals 11 := by
    rw [hMiddleReal 11 (by intro heq; have hv:=congrArg Fin.val heq; change (11:ℕ)=5 at hv; omega)]
    simp [a,cellLoadAfter,Function.update_apply,Fin.ext_iff]
  have hR12 : middle.reals 12=s.reals 12 := by
    rw [hMiddleReal 12 (by intro heq; have hv:=congrArg Fin.val heq; change (12:ℕ)=5 at hv; omega)]
    simp [a,cellLoadAfter,Function.update_apply,Fin.ext_iff]
  rw [hRun]
  refine ⟨rfl,hMiddleStatus,hMiddlePrec.trans hb,hMiddleBits,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hEntry] at hCounter
    exact CounterFrame_trans k s a _ (cellLoad_counter_frame k s) hCounter
  all_goals simp [numericalSetupAfter,resumed,Function.update_apply,Fin.ext_iff,
    hLow 5 (by change (5:ℕ)<32; decide),hLow 14 (by change (14:ℕ)<32; decide),
    hLow 15 (by change (15:ℕ)<32; decide),hLow 16 (by change (16:ℕ)<32; decide),
    hLow 7 (by change (7:ℕ)<32; decide),hLow 17 (by change (17:ℕ)<32; decide),
    hLow 18 (by change (18:ℕ)<32; decide),hLow 19 (by change (19:ℕ)<32; decide),
    hLow 20 (by change (20:ℕ)<32; decide),hLow 21 (by change (21:ℕ)<32; decide),
    hLow 22 (by change (22:ℕ)<32; decide),hMiddleCut,hR10,hR11,hR12]
  all_goals exact hMiddleCut

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
