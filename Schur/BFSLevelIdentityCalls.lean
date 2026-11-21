module
public import Schur.BFSLevelCounterFrame
public import Schur.BFSLevelReturns
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem fill_loop_reals (s : MachineState FillVM.fillProgram) (base i count : ℕ) :
    (FillVM.loopAfter s base i count).reals=s.reals := by
  induction count generalizing s i with
  | zero => rfl
  | succ count ih => exact ih (FillVM.stepAfter s base i) (i+1)

theorem strided_fill_loop_reals (s : MachineState StridedFillVM.stridedFillProgram)
    (base stride i count : ℕ) :
    (StridedFillVM.loopAfter s base stride i count).reals=s.reals := by
  induction count generalizing s i with
  | zero => rfl
  | succ count ih => exact ih (StridedFillVM.stepAfter s base stride i) (i+1)

theorem level_identity_fill_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (count base : ℕ)
    (hpc : s.pc=controlLabel k 440 (by decide)) (hs : s.status=.running)
    (hc : s.naturals 35=count) (hb : s.naturals 36=base) :
    let f := runFrom (levelProgram k) A tape s (4*count+4)
    f.pc=controlLabel k 83 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.reals=s.reals ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 40≤r.val → f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧
      ∀addr,f.memory addr=if base≤addr ∧ addr<base+count then s.reals 8 else s.memory addr := by
  dsimp only
  let e := identityFillEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let T := 4*count+3
  let middle := runFrom (levelProgram k) A tape s T
  have hsource := FillVM.fill_steps A tape u count base rfl hs hc hb
  have hpref := FillVM.fill_prefix_avoids_return A tape u count base rfl hs hc hb
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel T (fun j hj _=>hpref j hj)
  rw [hsource] at href
  rcases href with ⟨hMidPC,hMidReal,hMidNat,hMidMemory,hMidPrecision,hMidBits,hMidStatus⟩
  have hf := FillVM.fillAfter_frame u count base
  have hPC : middle.pc=controlLabel k 450 (by decide) := by rw [hf.1] at hMidPC; exact hMidPC
  have hStatus : middle.status=.running := hMidStatus.trans (hf.2.2.2.trans hs)
  have hNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 40≤r.val → middle.naturals r=s.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u s hrel T (fun j hj=>hpref j hj) r (by
      intro i heq; have hv:=congrArg Fin.val heq; change 32+i.val=r.val at hv
      have hi : i.val<8 := i.isLt
      rcases hr with hr|hr <;> omega)
  have hR : middle.reals=s.reals := by
    funext r
    by_cases hr : r=8
    · subst r
      have hu : (FillVM.fillAfter u count base).reals=u.reals := fill_loop_reals (FillVM.setupAfter u) base 0 count
      exact (hMidReal 0).trans (congrFun hu 0)
    · exact subroutine_real_frame e A tape u s hrel T (fun j hj=>hpref j hj) r (by
        intro i heq; have hi : i=0 := Fin.eq_zero i; subst i; exact hr heq.symm)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 83 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus,final]
  have hRun : runFrom (levelProgram k) A tape s (4*count+4)=final := by
    change runFrom (levelProgram k) A tape s (T+1)=_
    rw [runFrom_add,hFinish]
  rw [hRun]
  refine ⟨rfl,hStatus,hMidPrecision.trans hf.2.1,hMidBits.trans hf.2.2.1,hR,hNat,
    ⟨hNat 58 (Or.inr (by change (40:ℕ)≤58; decide)),hNat 59 (Or.inr (by change (40:ℕ)≤59; decide))⟩,?_⟩
  intro addr
  rw [show final.memory=middle.memory from rfl,hMidMemory,FillVM.fillAfter_memory]
  rfl

theorem level_identity_diagonal_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (count base stride : ℕ)
    (hpc : s.pc=controlLabel k 460 (by decide)) (hs : s.status=.running)
    (hc : s.naturals 35=count) (hb : s.naturals 36=base) (hst : s.naturals 37=stride) :
    let f := runFrom (levelProgram k) A tape s (5*count+4)
    f.pc=controlLabel k 90 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.reals=s.reals ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧
      ∀addr,f.memory addr=if ∃j,j<count ∧ addr=base+stride*j then s.reals 9 else s.memory addr := by
  dsimp only
  let e := identityDiagonalEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let T := 5*count+3
  let middle := runFrom (levelProgram k) A tape s T
  have hsource := StridedFillVM.fill_steps A tape u count base stride rfl hs hc hb hst
  have hpref := StridedFillVM.fill_prefix_avoids_return A tape u count base stride rfl hs hc hb hst
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have href := runFrom_subroutine e A tape u s hrel T (fun j hj _=>hpref j hj)
  rw [hsource] at href
  rcases href with ⟨hMidPC,hMidReal,hMidNat,hMidMemory,hMidPrecision,hMidBits,hMidStatus⟩
  have hf := StridedFillVM.fillAfter_frame u count base stride
  have hPC : middle.pc=controlLabel k 470 (by decide) := by rw [hf.1] at hMidPC; exact hMidPC
  have hStatus : middle.status=.running := hMidStatus.trans (hf.2.2.2.trans hs)
  have hNat : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 41≤r.val → middle.naturals r=s.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u s hrel T (fun j hj=>hpref j hj) r (by
      intro i heq; have hv:=congrArg Fin.val heq; change 32+i.val=r.val at hv
      have hi : i.val<9 := i.isLt
      rcases hr with hr|hr <;> omega)
  have hR : middle.reals=s.reals := by
    funext r
    by_cases hr : r=9
    · subst r
      have hu : (StridedFillVM.fillAfter u count base stride).reals=u.reals :=
        strided_fill_loop_reals (StridedFillVM.setupAfter u) base stride 0 count
      exact (hMidReal 0).trans (congrFun hu 0)
    · exact subroutine_real_frame e A tape u s hrel T (fun j hj=>hpref j hj) r (by
        intro i heq; have hi : i=0 := Fin.eq_zero i; subst i; exact hr heq.symm)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 90 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus,final]
  have hRun : runFrom (levelProgram k) A tape s (5*count+4)=final := by
    change runFrom (levelProgram k) A tape s (T+1)=_
    rw [runFrom_add,hFinish]
  rw [hRun]
  refine ⟨rfl,hStatus,hMidPrecision.trans hf.2.1,hMidBits.trans hf.2.2.1,hR,hNat,
    ⟨hNat 58 (Or.inr (by change (41:ℕ)≤58; decide)),hNat 59 (Or.inr (by change (41:ℕ)≤59; decide))⟩,?_⟩
  intro addr
  rw [show final.memory=middle.memory from rfl,hMidMemory,StridedFillVM.fillAfter_memory]
  rfl

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
