module
public import Schur.BFSLevelBlockContext
public import Schur.BFSLevelCellPhases
public import Schur.BFSLevelCutDispatch
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- After the old cell is copied, the actual two-cut branch inserts one marker and advances. -/
theorem nontrivial_cuts_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 126 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let m₁ := CellStorage.bisectStoredCell s.memory (s.naturals 13) (s.naturals 3)
      horizontal true (s.reals 5)
    let m₂ := CellStorage.bisectStoredCell m₁ (s.naturals 13) (s.naturals 3+s.naturals 6)
      horizontal false (s.reals 5)
    let f := runFrom (levelProgram k) A tape s 48
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.memory=Function.update m₂ (s.naturals 11+s.naturals 3+s.naturals 6) (s.reals 9) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 4 ∧ f.naturals 8=s.naturals 8+1 ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<24 → r≠3 → r≠8 →
        f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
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
  have hRun : runFrom (levelProgram k) A tape s 48=advanceAfter k h := by
    change runFrom (levelProgram k) A tape s ((((((((3+14)+2)+3)+14)+2)+7)+1)+2)=_
    rw [runFrom_add,runFrom_add,runFrom_add,runFrom_add,runFrom_add,runFrom_add,
      runFrom_add,runFrom_add,hA,hC,hD,hF,hH,hAdvance]
  have hbMem : b.memory=CellStorage.bisectStoredCell s.memory (s.naturals 13)
      (s.naturals 3) horizontal true (s.reals 5) := by
    simpa [b,a,firstCutSetupAfter,Function.update_apply,Fin.ext_iff] using hbMemory
  have hd13 : d.naturals 13=s.naturals 13 := hdCore 13 (by change BlockCoreRegister 13; norm_num [BlockCoreRegister])
  have hd38 : d.naturals 38=s.naturals 3+s.naturals 6 := by
    change b.naturals 3+b.naturals 6=s.naturals 3+s.naturals 6
    rw [hbCore 3 (by change BlockCoreRegister 3; norm_num [BlockCoreRegister]),hbCore 6 (by change BlockCoreRegister 6; norm_num [BlockCoreRegister])]
  have hdReal : d.reals=s.reals := hbReals
  have heMem : e.memory=CellStorage.bisectStoredCell
      (CellStorage.bisectStoredCell s.memory (s.naturals 13) (s.naturals 3) horizontal true (s.reals 5))
      (s.naturals 13) (s.naturals 3+s.naturals 6) horizontal false (s.reals 5) := by
    change e.memory=CellStorage.bisectStoredCell d.memory (d.naturals 13) (d.naturals 38)
      horizontal false (d.reals 5) at heMemory
    rw [hd13,hd38,hdReal] at heMemory
    change e.memory=CellStorage.bisectStoredCell b.memory (s.naturals 13)
      (s.naturals 3+s.naturals 6) horizontal false (s.reals 5) at heMemory
    rw [hbMem] at heMemory
    exact heMemory
  have heReal : e.reals=s.reals := heReals.trans hdReal
  have hgMem : g.memory=Function.update
      (CellStorage.bisectStoredCell
        (CellStorage.bisectStoredCell s.memory (s.naturals 13) (s.naturals 3) horizontal true (s.reals 5))
        (s.naturals 13) (s.naturals 3+s.naturals 6) horizontal false (s.reals 5))
      (s.naturals 11+s.naturals 3+s.naturals 6) (s.reals 9) := by
    change g.memory=Function.update e.memory (e.naturals 11+e.naturals 3+e.naturals 6) (e.reals 9) at hgMemory
    rw [heCore 11 (by change BlockCoreRegister 11; norm_num [BlockCoreRegister]),heCore 3 (by change BlockCoreRegister 3; norm_num [BlockCoreRegister]),
      heCore 6 (by change BlockCoreRegister 6; norm_num [BlockCoreRegister]),heReal,heMem] at hgMemory
    exact hgMemory
  rw [hRun]
  refine ⟨rfl,hgStatus,hgMem,hgPrecision.trans (hePrecision.trans hbPrecision),
    hgBits.trans (heBits.trans hbBits),?_,?_,?_,?_,hgReals.trans heReal⟩
  · change Function.update g.naturals 8 (g.naturals 8+1) 4=s.naturals 4
    simpa [Function.update_apply,Fin.ext_iff] using hgCore 4 (by change BlockCoreRegister 4; norm_num [BlockCoreRegister])
  · change Function.update (Function.update g.naturals 8 (g.naturals 8+1)) 3
      ((Function.update g.naturals 8 (g.naturals 8+1)) 4) 8=s.naturals 8+1
    simp [Function.update_apply,Fin.ext_iff,hgCore 8 (by change BlockCoreRegister 8; norm_num [BlockCoreRegister])]
  · intro r hr h3 h8
    change Function.update (Function.update g.naturals 8 (g.naturals 8+1)) 3
      ((Function.update g.naturals 8 (g.naturals 8+1)) 4) r=s.naturals r
    rw [Function.update_of_ne h3,Function.update_of_ne h8]
    exact hgCore r (Or.inl hr)
  · constructor
    · simpa [h,advanceAfter,incrementCountAfter,Function.update_apply,Fin.ext_iff] using
        hgCore 58 (by change BlockCoreRegister 58; norm_num [BlockCoreRegister])
    · simpa [h,advanceAfter,incrementCountAfter,Function.update_apply,Fin.ext_iff] using
        hgCore 59 (by change BlockCoreRegister 59; norm_num [BlockCoreRegister])

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
