module
public import Schur.SamplerLogExecution
public import Schur.SamplerLinkedSeriesBounds
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerLogVM
open Operational NativeControl.Compiler SamplerOddVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem log_prefix_naturals_reset (s : MachineState logProgram) (b M : ℕ)
    (h : ∀r,s.naturals r≤M) :
    ∀r,(logPrefix s b).naturals r≤M := by
  intro r
  simp only [logPrefix,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem log_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b J M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hv : -1<realValue (s.reals 5))
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) (hLiteral : NativeLiteralBound logProgram M) :
    ((runFrom logProgram A tape s (11*J+15)).pc=26 ∧
      (runFrom logProgram A tape s (11*J+15)).status=.running) ∧
    (∀r,(runFrom logProgram A tape s (11*J+15)).naturals r≤M) ∧
    ∀t,t≤11*J+15 → ∀r,(runFrom logProgram A tape s t).naturals r≤M^(2^11) := by
  let L:=11*J+6
  let pre:=logPrefix s b
  let src:=projectState logEmbedding.toRegisterEmbedding 0 pre
  let mid:=runFrom logProgram A tape pre L
  have hN:logProgram.extraNaturals=8:=rfl
  have hone:realValue (roundBits b 1)=1:=by
    simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0
  have hden:realValue (roundBits b
      (realValue (s.reals 5)+realValue (roundBits b 1)))≠0:=by
    rw [hone]
    exact (qrRoundReal_pos b hb _ (by linarith)).ne'
  have hPrefix:=log_prefix_steps A tape s b hpc hs hp hden
  have hPreNat:=log_prefix_naturals_reset s b M hNat
  have hPreJ:s.naturals 4=J:=hJ
  have hSrcJ:src.naturals 4=J:=by
    change pre.naturals 4=J
    simpa [pre,logPrefix,Function.update_apply,Fin.ext_iff,hN] using hJ
  have hSrcMode:src.naturals 9=0:=by
    change pre.naturals 9=0
    simp [pre,logPrefix]
  have hsrc:=odd_entry_active A tape src b hb J 0 rfl hs hp hSrcJ hSrcMode
  have hrel:StateRelation logEmbedding.toRegisterEmbedding src pre:=
    projectState_relation _ 0 pre rfl
  have hlift:=runFrom_subroutine logEmbedding A tape src pre hrel L
    (fun i hi _=>hsrc.2.2 i hi)
  have hMidPc:mid.pc=23:=by
    have h:=hlift.1
    rw [hsrc.1] at h
    exact h
  have hMidS:mid.status=.running:=hlift.2.2.2.2.2.2.trans hsrc.2.1
  have hSrcP:(runFrom oddProgram A tape src L).precision=some b:=by
    rw [odd_return_from_entry A tape src b hb J 0 rfl hs hp hSrcJ hSrcMode]
    exact ((odd_after_frame (oddInitialize src b) b 0 0 J).2.2.1).trans hp
  have hMidP:mid.precision=some b:=hlift.2.2.2.2.1.trans hSrcP
  have hCall:=linked_odd_natural_bounds logEmbedding (fun _ h=>h) A tape pre b J 0 M
    rfl hs hp hb hSrcJ hSrcMode (by decide) hM hPreNat hbudget
  have hMidNat:∀r,mid.naturals r≤M:=hCall.2
  have hFinish:=log_finish_steps A tape mid b hMidPc hMidS hMidP
  have hRun:runFrom logProgram A tape s (6+(L+3))=logFinish mid b:=by
    rw [runFrom_add,hPrefix,runFrom_add]
    exact hFinish
  have hCost:11*J+15=6+(L+3):=by dsimp [L];omega
  refine ⟨?_,?_,?_⟩
  · rw [hCost,hRun]
    exact ⟨rfl,hMidS⟩
  · rw [hCost,hRun]
    exact hMidNat
  · have hFirst:∀t,t≤6 → ∀r,
        (runFrom logProgram A tape s t).naturals r≤M^(2^11):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 6 hM hLiteral hNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hLast:∀t,t≤3 → ∀r,
        (runFrom logProgram A tape mid t).naturals r≤M^(2^11):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape mid M 3 hM hLiteral hMidNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hRest:=prefix_naturals_append A tape pre mid L 3 (M^(2^11)) rfl hCall.1 hLast
    rw [hCost]
    exact prefix_naturals_append A tape s pre 6 (L+3) (M^(2^11)) hPrefix hFirst hRest

theorem log_entry_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b J M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hv : -1<realValue (s.reals 5))
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) (hLiteral : NativeLiteralBound logProgram M) :
    ∀t,∀r,(runFrom logProgram A tape s t).naturals r≤M^(2^11) := by
  have h:=log_entry_natural_bounds A tape s b J M
    hpc hs hp hb hJ hv hM hNat hbudget hLiteral
  exact runFrom_bound_of_active_return A tape s (11*J+15) _ 26 0
    (log_code_outside 26 (Or.inr (by decide))) h.1.1 h.2.2

end SchurFormal.SamplerLogVM
