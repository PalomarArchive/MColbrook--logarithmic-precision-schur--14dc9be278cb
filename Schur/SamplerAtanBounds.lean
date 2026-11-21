module
public import Schur.SamplerAtanExecution
public import Schur.SamplerLinkedSeriesBounds
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerAtanVM
open Operational NativeControl.Compiler SamplerOddVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem atan_prefix_naturals_reset (s : MachineState atanProgram) (b M : ℕ)
    (hM : 2≤M) (h : ∀r,s.naturals r≤M) :
    ∀r,(atanPrefix s b).naturals r≤M := by
  intro r
  simp only [atanPrefix,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem atan_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (b J M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hv : 0<s.naturals 7)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) (hLiteral : NativeLiteralBound atanProgram M) :
    ((runFrom atanProgram A tape s (11*J+14)).pc=26 ∧
      (runFrom atanProgram A tape s (11*J+14)).status=.running) ∧
    (∀r,(runFrom atanProgram A tape s (11*J+14)).naturals r≤M) ∧
    ∀t,t≤11*J+14 → ∀r,(runFrom atanProgram A tape s t).naturals r≤M^(2^11) := by
  let L:=11*J+6
  let pre:=atanPrefix s b
  let src:=projectState atanEmbedding.toRegisterEmbedding 0 pre
  let mid:=runFrom atanProgram A tape pre L
  have hN:atanProgram.extraNaturals=8:=rfl
  have hden:realValue (roundBits b ((s.naturals 7 : ℕ) : ℝ))≠0:=by
    exact (qrRoundReal_pos b hb _ (Nat.cast_pos.mpr hv)).ne'
  have hPrefix:=atan_prefix_steps A tape s b hpc hs hp hden
  have hPreNat:=atan_prefix_naturals_reset s b M hM hNat
  have hPreJ:s.naturals 4=J:=hJ
  have hSrcJ:src.naturals 4=J:=by
    change pre.naturals 4=J
    simpa [pre,atanPrefix,Function.update_apply,Fin.ext_iff,hN] using hJ
  have hSrcMode:src.naturals 9=1:=by
    change pre.naturals 9=1
    simp [pre,atanPrefix]
  have hsrc:=odd_entry_active A tape src b hb J 1 rfl hs hp hSrcJ hSrcMode
  have hrel:StateRelation atanEmbedding.toRegisterEmbedding src pre:=
    projectState_relation _ 0 pre rfl
  have hlift:=runFrom_subroutine atanEmbedding A tape src pre hrel L
    (fun i hi _=>hsrc.2.2 i hi)
  have hMidPc:mid.pc=23:=by
    have h:=hlift.1
    rw [hsrc.1] at h
    exact h
  have hMidS:mid.status=.running:=hlift.2.2.2.2.2.2.trans hsrc.2.1
  have hSrcP:(runFrom oddProgram A tape src L).precision=some b:=by
    rw [odd_return_from_entry A tape src b hb J 1 rfl hs hp hSrcJ hSrcMode]
    exact ((odd_after_frame (oddInitialize src b) b 1 0 J).2.2.1).trans hp
  have hMidP:mid.precision=some b:=hlift.2.2.2.2.1.trans hSrcP
  have hCall:=linked_odd_natural_bounds atanEmbedding (fun _ h=>h) A tape pre b J 1 M
    rfl hs hp hb hSrcJ hSrcMode (by decide) hM hPreNat hbudget
  have hMidNat:∀r,mid.naturals r≤M:=hCall.2
  have hFinish:=atan_finish_steps A tape mid hMidPc hMidS
  have hRun:runFrom atanProgram A tape s (6+(L+2))=atanFinish mid:=by
    rw [runFrom_add,hPrefix,runFrom_add]
    exact hFinish
  have hCost:11*J+14=6+(L+2):=by dsimp [L];omega
  refine ⟨?_,?_,?_⟩
  · rw [hCost,hRun]
    exact ⟨rfl,hMidS⟩
  · rw [hCost,hRun]
    exact hMidNat
  · have hFirst:∀t,t≤6 → ∀r,
        (runFrom atanProgram A tape s t).naturals r≤M^(2^11):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 6 hM hLiteral hNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hLast:∀t,t≤2 → ∀r,
        (runFrom atanProgram A tape mid t).naturals r≤M^(2^11):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape mid M 2 hM hLiteral hMidNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hRest:=prefix_naturals_append A tape pre mid L 2 (M^(2^11)) rfl hCall.1 hLast
    rw [hCost]
    exact prefix_naturals_append A tape s pre 6 (L+2) (M^(2^11)) hPrefix hFirst hRest

theorem atan_entry_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (b J M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hv : 0<s.naturals 7)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) (hLiteral : NativeLiteralBound atanProgram M) :
    ∀t,∀r,(runFrom atanProgram A tape s t).naturals r≤M^(2^11) := by
  have h:=atan_entry_natural_bounds A tape s b J M
    hpc hs hp hb hJ hv hM hNat hbudget hLiteral
  exact runFrom_bound_of_active_return A tape s (11*J+14) _ 26 0
    (atan_code_outside 26 (Or.inr (by decide))) h.1.1 h.2.2

end SchurFormal.SamplerAtanVM
