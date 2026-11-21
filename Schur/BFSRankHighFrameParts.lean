module
public import Schur.BFSLevelNontrivialCuts
public import Schur.BFSLevelTrivialRanks
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
set_option linter.unusedVariables false
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
/- Phase construction reuses the checked structural proofs by the scalar_full_orbit
agent. The added claims expose their preserved high-register fields. -/
@[expose] def RankFrameRegister (r:ℕ) : Prop :=
  (r<32 ∨ 52≤r) ∧ r<64 ∧ r≠3 ∧ r≠8 ∧ r≠24 ∧ r≠25

theorem nontrivial_cuts_register_frame {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape:Fin cap→Bool) (s:MachineState (levelProgram k)) (horizontal:Bool)
    (hpc:s.pc=controlLabel k 126 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2) :
    ∀ (r : Fin ((levelProgram k).extraNaturals+3)),RankFrameRegister (Fin.val r)→
      (runFrom (levelProgram k) A tape s 48).naturals r=s.naturals r := by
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
  rw [hRun]
  intro r hr
  rcases hr with ⟨hside,h64,h3,h8,h24,h25⟩
  have nr3 : r≠3 := by intro he;have hv:=congrArg Fin.val he;change r.val=3 at hv;omega
  have nr8 : r≠8 := by intro he;have hv:=congrArg Fin.val he;change r.val=8 at hv;omega
  change Function.update (Function.update g.naturals 8 (g.naturals 8+1)) 3
    ((Function.update g.naturals 8 (g.naturals 8+1)) 4) r=s.naturals r
  rw [Function.update_of_ne nr3,Function.update_of_ne nr8]
  by_cases core:BlockCoreRegister r.val
  · exact hgCore r core
  · have mid:26≤r.val ∧ r.val<29:=by dsimp [BlockCoreRegister] at core;omega
    have off (i : Fin ((levelProgram k).extraNaturals+3)) (hi : (i.val < 26) ∨ (28 < i.val)) : r≠i := by
      intro he;subst r;omega
    have aeq:a.naturals r=s.naturals r:=by
      simp only [a,firstCutSetupAfter,
        Function.update_of_ne (off 38 (by right;change 28<(38:ℕ);decide)),
        Function.update_of_ne (off 25 (by left;change (25:ℕ)<26;decide)),
        Function.update_of_ne (off 36 (by right;change 28<(36:ℕ);decide))]
    have beq:b.naturals r=s.naturals r:=(hbNat r (Or.inl (by omega))).trans aeq
    have deq:d.naturals r=s.naturals r:=by
      change (secondCutSetupAfter k c).naturals r=_
      simp only [secondCutSetupAfter,
        Function.update_of_ne (off 38 (by right;change 28<(38:ℕ);decide)),
        Function.update_of_ne (off 25 (by left;change (25:ℕ)<26;decide)),
        Function.update_of_ne (off 36 (by right;change 28<(36:ℕ);decide))]
      exact beq
    have eeq:e.naturals r=s.naturals r:=(heNat r (Or.inl (by omega))).trans deq
    exact (hgNat r (Or.inl (by omega))).trans eeq


theorem trivial_rank_register_frame {inputOrder cap:ℕ}
    (k:LocalSplitKernel) (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape:Fin cap→Bool) (s:MachineState (levelProgram k)) (horizontal lower:Bool)
    (hpc:s.pc=controlLabel k 101 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0)
    (hrank:if lower then s.naturals 6=s.naturals 5 ∧ s.naturals 6≠0 else s.naturals 6=0)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2) :
    ∀ (r : Fin ((levelProgram k).extraNaturals+3)),RankFrameRegister (Fin.val r)→
      (runFrom (levelProgram k) A tape s (if lower then 22 else 21)).naturals r=s.naturals r := by
  let first := trivialCutAfter k s (if lower then 1 else 0)
  let branchTime := if lower then 5 else 4
  have hBranch : runFrom (levelProgram k) A tape s branchTime=first := by
    cases lower with
    | false => exact zero_rank_cut_steps k A tape s hpc hs hz hrank
    | true => exact full_rank_cut_steps k A tape s hpc hs hz hrank.1 hrank.2
  have hh' : first.naturals 22=if horizontal then 1 else 0 := by
    simpa [first,trivialCutAfter,Function.update_apply,Fin.ext_iff] using hh
  have hl' : first.naturals 36=if lower then 1 else 0 := by simp [first,trivialCutAfter,Fin.ext_iff]
  have hphase : first.naturals 25=0 := by simp [first,trivialCutAfter,Fin.ext_iff]
  have hz' : first.naturals 30=0 := by simpa [first,trivialCutAfter,Fin.ext_iff] using hz
  have h1' : first.naturals 31=1 := by simpa [first,trivialCutAfter,Fin.ext_iff] using h1
  have h2' : first.naturals 29=2 := by simpa [first,trivialCutAfter,Fin.ext_iff] using h2
  obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hStart,hNat,hCounter,hReals⟩ :=
    trivial_cut_return k A tape first horizontal lower rfl hs hh' hl' hphase hz' h1' h2'
  have hTime : (if lower then 22 else 21)=branchTime+17 := by cases lower <;> rfl
  rw [hTime,runFrom_add,hBranch]
  intro r hr
  rcases hr with ⟨hside,h64,h3,h8,h24,h25⟩
  have nr3:r≠3:=by intro he;have hv:=congrArg Fin.val he;change r.val=3 at hv;omega
  have nr25:r≠25:=by intro he;have hv:=congrArg Fin.val he;change r.val=25 at hv;omega
  have off (i : Fin ((levelProgram k).extraNaturals+3)) (lo : 32 ≤ i.val) (hi : i.val < 52) : r≠i := by
    intro he;subst r;omega
  have pure:first.naturals r=s.naturals r:=by
    simp only [first,trivialCutAfter,Function.update_of_ne (off 38 (by change 32≤(38:ℕ);decide) (by change (38:ℕ)<52;decide)),
      Function.update_of_ne nr25,
      Function.update_of_ne (off 36 (by change 32≤(36:ℕ);decide) (by change (36:ℕ)<52;decide))]
  exact (hNat r (by rcases hside with h|h;exact Or.inl h;exact Or.inr (by omega)) nr3).trans pure

#print axioms nontrivial_cuts_register_frame
#print axioms trivial_rank_register_frame
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
