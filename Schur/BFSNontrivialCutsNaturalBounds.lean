module
public import Schur.BFSCellPhaseNaturalBounds
public import Schur.BFSControlNaturalReset
public import Schur.BFSLevelNontrivialCuts
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

-- Reuses the actual named phase construction by the scalar_full_orbit agent.
theorem nontrivial_cuts_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 126 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hCellFirst : s.naturals 13+4*s.naturals 3+3≤M)
    (hCellSecond : s.naturals 13+4*(s.naturals 3+s.naturals 6)+3≤M)
    (hLeader : s.naturals 3+s.naturals 6≤M)
    (hMarkerEnd : s.naturals 11+s.naturals 3+s.naturals 6≤M)
    (hCount : s.naturals 8+1≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    (∀r,(runFrom (levelProgram k) A tape s 48).naturals r≤M) ∧
    (∀u,u≤48 → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64)) := by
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
  have aNat:=first_cut_setup_natural_reset k s M (by omega) hNat
  have bBounds:=endpoint_phase_natural_bounds k A tape a horizontal true rfl hs haHor haLower
    haZero haOne haTwo M hM aNat (by
      simpa [a,firstCutSetupAfter,Function.update_apply,Fin.ext_iff] using hCellFirst) literal
  have cNat : ∀r,c.naturals r≤M:=bBounds.1
  have dNat:=second_cut_setup_natural_reset k c M (by omega) cNat (by
    change b.naturals 3+b.naturals 6≤M
    rw [hbCore 3 (by change BlockCoreRegister 3;norm_num [BlockCoreRegister]),
      hbCore 6 (by change BlockCoreRegister 6;norm_num [BlockCoreRegister])]
    exact hLeader)
  have d13:d.naturals 13=s.naturals 13:=hdCore 13 (by change BlockCoreRegister 13;norm_num [BlockCoreRegister])
  have d38:d.naturals 38=s.naturals 3+s.naturals 6:=by
    change b.naturals 3+b.naturals 6=s.naturals 3+s.naturals 6
    rw [hbCore 3 (by change BlockCoreRegister 3;norm_num [BlockCoreRegister]),
      hbCore 6 (by change BlockCoreRegister 6;norm_num [BlockCoreRegister])]
  have eBounds:=endpoint_phase_natural_bounds k A tape d horizontal false rfl hbStatus hdHor hdLower
    hdZero hdOne hdTwo M hM dNat (by rw [d13,d38];exact hCellSecond) literal
  have fNat : ∀r,f.naturals r≤M:=eBounds.1
  have gBounds:=marker_phase_natural_bounds k A tape f rfl heStatus heZero heOne heTwo M (by omega) fNat (by
    change e.naturals 11+e.naturals 3+e.naturals 6≤M
    rw [heCore 11 (by change BlockCoreRegister 11;norm_num [BlockCoreRegister]),
      heCore 3 (by change BlockCoreRegister 3;norm_num [BlockCoreRegister]),
      heCore 6 (by change BlockCoreRegister 6;norm_num [BlockCoreRegister])]
    exact hMarkerEnd) literal
  have hNatEnd:=increment_count_natural_reset k g M gBounds.1 (by
    rw [hgCore 8 (by change BlockCoreRegister 8;norm_num [BlockCoreRegister])]
    exact hCount)
  constructor
  · rw [hRun]
    exact advance_natural_reset k h M hNatEnd
  · exact sweep_fixed_prefix_naturals k A tape s M 48 (by omega) literal hNat (by decide)

#print axioms nontrivial_cuts_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
