module
public import Schur.BFSLevelCounterFrame
public import Schur.BFSLevelReturns
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The endpoint subroutine changes exactly one stored cell endpoint. -/
theorem level_endpoint_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (base leader : ℕ) (horizontal lower : Bool)
    (hpc : s.pc=controlLabel k 400 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 35=if horizontal then 1 else 0)
    (hl : s.naturals 36=if lower then 1 else 0)
    (hb : s.naturals 37=base) (hn : s.naturals 38=leader) :
    let f := runFrom (levelProgram k) A tape s 11
    f.pc=controlLabel k 143 (by decide) ∧ f.status=.running ∧
      f.memory=CellStorage.bisectStoredCell s.memory base leader horizontal lower (s.reals 5) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val →
        f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
  let e := endpointEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let middle := runFrom (levelProgram k) A tape s 10
  have hsource := CellEndpointVM.endpoint_steps A tape u base leader horizontal lower rfl hs hh hl hb hn
  have hpref := CellEndpointVM.endpoint_prefix_avoids_return A tape u base leader horizontal lower
    rfl hs hh hl hb hn
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel 10 (fun j hj _=>hpref j hj)
  rw [hsource] at href
  rcases href with ⟨hMidPC,hMidReal,hMidNat,hMidMemory,hMidPrecision,hMidBits,hMidStatus⟩
  have hPC : middle.pc=controlLabel k 415 (by decide) := hMidPC
  have hStatus : middle.status=.running := hMidStatus.trans hs
  have hNatural : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val →
      middle.naturals r=s.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u s hrel 10 (fun j hj=>hpref j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 32+i.val=r.val at hv
      have hi : i.val<11 := i.isLt
      rcases hr with hr|hr <;> omega)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 143 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus,final]
  have hRun : runFrom (levelProgram k) A tape s 11=final := by
    change runFrom (levelProgram k) A tape s (10+1)=_
    rw [runFrom_add,hFinish]
  rw [hRun]
  refine ⟨rfl,hStatus,hMidMemory,hMidPrecision,hMidBits,hNatural,
    ⟨hNatural 58 (Or.inr (by change (43:ℕ)≤58; decide)),
    hNatural 59 (Or.inr (by change (43:ℕ)≤59; decide))⟩,?_⟩
  funext r
  by_cases hr : r=5
  · subst r
    exact hMidReal 0
  · exact subroutine_real_frame e A tape u s hrel 10 (fun j hj=>hpref j hj) r (by
      intro i heq
      have hi : i=0 := Fin.eq_zero i
      subst i
      exact hr heq.symm)

/-- The marker insertion reaches the count increment through its actual return jump. -/
theorem level_marker_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (base start rank : ℕ)
    (hpc : s.pc=controlLabel k 430 (by decide)) (hs : s.status=.running)
    (hb : s.naturals 35=base) (hstart : s.naturals 36=start) (hr : s.naturals 37=rank) :
    let f := runFrom (levelProgram k) A tape s 4
    f.pc=controlLabel k 151 (by decide) ∧ f.status=.running ∧
      f.memory=Function.update s.memory (base+start+rank) (s.reals 9) ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 39≤r.val →
        f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧ f.reals=s.reals := by
  dsimp only
  let e := markerEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let middle := runFrom (levelProgram k) A tape s 3
  have hsource := MarkerStoreVM.marker_steps A tape u base start rank rfl hs hb hstart hr
  have hpref := MarkerStoreVM.marker_prefix_avoids_return A tape u base start rank rfl hs hb hstart hr
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel 3 (fun j hj _=>hpref j hj)
  rw [hsource] at href
  rcases href with ⟨hMidPC,hMidReal,hMidNat,hMidMemory,hMidPrecision,hMidBits,hMidStatus⟩
  have hPC : middle.pc=controlLabel k 433 (by decide) := hMidPC
  have hStatus : middle.status=.running := hMidStatus.trans hs
  have hNatural : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 39≤r.val →
      middle.naturals r=s.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u s hrel 3 (fun j hj=>hpref j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 32+i.val=r.val at hv
      have hi : i.val<7 := i.isLt
      rcases hr with hr|hr <;> omega)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 151 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus,final]
  have hRun : runFrom (levelProgram k) A tape s 4=final := by
    change runFrom (levelProgram k) A tape s (3+1)=_
    rw [runFrom_add,hFinish]
  rw [hRun]
  refine ⟨rfl,hStatus,hMidMemory,hMidPrecision,hMidBits,hNatural,
    ⟨hNatural 58 (Or.inr (by change (39:ℕ)≤58; decide)),
    hNatural 59 (Or.inr (by change (39:ℕ)≤59; decide))⟩,?_⟩
  funext r
  by_cases hr : r=9
  · subst r
    exact hMidReal 0
  · exact subroutine_real_frame e A tape u s hrel 3 (fun j hj=>hpref j hj) r (by
      intro i heq
      have hi : i=0 := Fin.eq_zero i
      subst i
      exact hr heq.symm)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
