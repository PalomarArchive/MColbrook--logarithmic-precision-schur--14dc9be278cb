module
public import Schur.SamplerTrigExecution
public import Schur.SamplerTaylorBounds
public import Schur.NativeLiteralBudget
public import Schur.NativeSubroutineBounds
public import Schur.NativeReturnBounds
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerTrigVM
open Operational NativeControl.Compiler SamplerTaylorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

@[expose] noncomputable def trigBudgetBase (M : ℕ) : ℕ :=
  M+nativeLiteralBudget trigProgram+2
@[expose] noncomputable def trigBudget (M : ℕ) : ℕ :=
  ((trigBudgetBase M)^2)^(2^12)

theorem trig_prefix_naturals_reset (s : MachineState trigProgram) (b M : ℕ)
    (hM : 2≤M) (h : ∀r,s.naturals r≤M) :
    ∀r,(trigPrefix s b).naturals r≤M := by
  have h4 : s.naturals (4 : Fin 11) <= M := h 4
  intro r
  change Fin 11 at r
  simp only [trigPrefix,Function.update_apply]
  split_ifs <;> first | exact h r | omega

theorem trig_entry_prefix_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b J offset M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hoffsetReg : s.naturals 7=offset)
    (hoffset : offset≤1) (hNat : ∀r,s.naturals r≤M^2)
    (hbudget : 2*J+4≤M) :
    ((runFrom trigProgram A tape s (12*(J-1)+15)).pc=28 ∧
      (runFrom trigProgram A tape s (12*(J-1)+15)).status=.running) ∧
    ∀t,t≤12*(J-1)+15 → ∀r,
      (runFrom trigProgram A tape s t).naturals r≤(trigBudget M)^4 := by
  have hN : trigProgram.extraNaturals=8 := rfl
  let D:=trigBudgetBase M
  let H:=trigBudget M
  let L:=12*(J-1)+6
  let pre:=trigPrefix s b
  let src:=projectState trigEmbedding.toRegisterEmbedding 0 pre
  let mid:=runFrom trigProgram A tape pre L
  have hD:2≤D:=by dsimp [D,trigBudgetBase];omega
  have hMD:M≤D:=by dsimp [D,trigBudgetBase];omega
  have hDD:D≤D^2:=Nat.le_self_pow (by decide) D
  have hDH:D^2≤H:=Nat.le_self_pow (by decide) (D^2)
  have hH:2≤H:=hD.trans (hDD.trans hDH)
  have hHG:H≤H^4:=Nat.le_self_pow (by decide) H
  have hNatD:∀r,s.naturals r≤D^2:=fun r=>
    (hNat r).trans (Nat.pow_le_pow_left hMD 2)
  have hLiteralD:NativeLiteralBound trigProgram (D^2):=by
    intro pc dst k next hc
    exact (nativeLiteralBudget_spec trigProgram pc dst k next hc).trans
      (by dsimp [D,trigBudgetBase] at *;omega)
  have hpreNat:∀r,pre.naturals r≤D^2:=
    trig_prefix_naturals_reset s b (D^2) (hD.trans hDD) hNatD
  have hSrcPc:src.pc=0:=rfl
  have hSrcS:src.status=.running:=hs
  have hSrcP:src.precision=some b:=hp
  have hSrcJ:src.naturals 4=J-1:=by
    change pre.naturals 4=J-1
    simp [pre,trigPrefix,hJ,Function.update_apply,Fin.ext_iff,hN]
  have hSrcOffset:src.naturals 7=offset:=by
    change pre.naturals 7=offset
    simpa [pre,trigPrefix,Function.update_apply,Fin.ext_iff,hN] using hoffsetReg
  have hSrcNat:∀r,src.naturals r≤D^2:=fun r=>hpreNat r
  have hsrc:=taylor_entry_active A tape src b hb (J-1) offset
    hSrcPc hSrcS hSrcP hSrcJ hSrcOffset
  have hrel:StateRelation trigEmbedding.toRegisterEmbedding src pre:=
    projectState_relation _ 0 pre rfl
  have hlift:=runFrom_subroutine trigEmbedding A tape src pre hrel L
    (fun i hi _=>hsrc.2.2 i hi)
  have hMidPc:mid.pc=25:=by
    have h:=hlift.1
    rw [hsrc.1] at h
    exact h
  have hMidS:mid.status=.running:=hlift.2.2.2.2.2.2.trans hsrc.2.1
  have hSourceBound:∀t,t≤L → ∀r,(runFrom trigProgram A tape pre t).naturals r≤H:=by
    apply subroutine_prefix_naturals_bound trigEmbedding 17 0 rfl (fun _ h=>h)
      A tape pre L H rfl hsrc.2.1
    · exact fun r=>(hpreNat r).trans hDH
    · intro t ht r
      exact taylor_entry_all_naturals A tape src b (J-1) offset D
        hSrcPc hSrcS hSrcP hb hSrcJ hSrcOffset hoffset hD hSrcNat (by omega) t r
  have hFinish:=trig_finish_steps A tape mid hMidPc hMidS
  have hRun:runFrom trigProgram A tape s (7+(L+2))=trigFinish mid:=by
    rw [runFrom_add,trig_prefix_steps A tape s b hpc hs hp,runFrom_add]
    exact hFinish
  have hCost:12*(J-1)+15=7+(L+2):=by dsimp [L];omega
  constructor
  · rw [hCost,hRun]
    exact ⟨rfl,hMidS⟩
  · have hFirst:∀t,t≤7 → ∀r,
        (runFrom trigProgram A tape s t).naturals r≤H^4:=by
      intro t ht r
      exact ((runFrom_prefix_naturals_bound A tape s (D^2) 7 (hD.trans hDD)
        hLiteralD hNatD t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))).trans hHG
    have hMidNat:∀r,mid.naturals r≤H:=hSourceBound L le_rfl
    have hLiteralH:NativeLiteralBound trigProgram H:=by
      intro pc dst k next hc
      exact (hLiteralD pc dst k next hc).trans hDH
    have hLast:∀t,t≤2 → ∀r,
        (runFrom trigProgram A tape mid t).naturals r≤H^4:=by
      exact runFrom_prefix_naturals_bound A tape mid H 2 hH hLiteralH hMidNat
    have hRest:=prefix_naturals_append A tape pre mid L 2 (H^4) rfl
      (fun t ht r=>(hSourceBound t ht r).trans hHG) hLast
    rw [hCost]
    exact prefix_naturals_append A tape s pre 7 (L+2) (H^4)
      (trig_prefix_steps A tape s b hpc hs hp) hFirst hRest

theorem trig_entry_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b J offset M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hoffsetReg : s.naturals 7=offset)
    (hoffset : offset≤1) (hNat : ∀r,s.naturals r≤M^2)
    (hbudget : 2*J+4≤M) :
    ∀t,∀r,(runFrom trigProgram A tape s t).naturals r≤(trigBudget M)^4 := by
  have h:=trig_entry_prefix_bounded A tape s b J offset M
    hpc hs hp hb hJ hoffsetReg hoffset hNat hbudget
  exact runFrom_bound_of_active_return A tape s (12*(J-1)+15) _ 28 0
    (trig_code_outside 28 (Or.inr (by decide))) h.1.1 h.2

end SchurFormal.SamplerTrigVM
