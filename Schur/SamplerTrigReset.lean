module
public import Schur.SamplerTrigBounds
public import Schur.SamplerLinkedSeriesBounds
public section
namespace SchurFormal.SamplerTrigVM
open Operational NativeControl.Compiler SamplerTaylorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem trig_entry_return_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b J offset M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hoffsetReg : s.naturals 7=offset)
    (hoffset : offset≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : (2*J+4)^2≤M) :
    ∀r,(runFrom trigProgram A tape s (12*(J-1)+15)).naturals r≤M := by
  let L:=12*(J-1)+6
  let pre:=trigPrefix s b
  let src:=projectState trigEmbedding.toRegisterEmbedding 0 pre
  let mid:=runFrom trigProgram A tape pre L
  have hN : trigProgram.extraNaturals=8 := rfl
  have hPrefix:=trig_prefix_steps A tape s b hpc hs hp
  have hPreNat:=trig_prefix_naturals_reset s b M hM hNat
  have hSrcJ:src.naturals 4=J-1:=by
    change pre.naturals 4=J-1
    simp [pre,trigPrefix,hJ,Function.update_apply,Fin.ext_iff,hN]
  have hSrcOffset:src.naturals 7=offset:=by
    change pre.naturals 7=offset
    simpa [pre,trigPrefix,Function.update_apply,Fin.ext_iff,hN] using hoffsetReg
  have hsrc:=taylor_entry_active A tape src b hb (J-1) offset
    rfl hs hp hSrcJ hSrcOffset
  have hrel:StateRelation trigEmbedding.toRegisterEmbedding src pre:=
    projectState_relation _ 0 pre rfl
  have hlift:=runFrom_subroutine trigEmbedding A tape src pre hrel L
    (fun i hi _=>hsrc.2.2 i hi)
  have hMidPc:mid.pc=25:=by
    have h:=hlift.1
    rw [hsrc.1] at h
    exact h
  have hMidS:mid.status=.running:=hlift.2.2.2.2.2.2.trans hsrc.2.1
  have hBudget' : (2*(J-1)+4)^2≤M:=
    (Nat.pow_le_pow_left (by omega : 2*(J-1)+4≤2*J+4) 2).trans hbudget
  have hCall:=linked_taylor_natural_bounds trigEmbedding (fun _ h=>h) A tape pre
    b (J-1) offset M rfl hs hp hb hSrcJ hSrcOffset hoffset hM hPreNat hBudget'
  have hMidNat:∀r,mid.naturals r≤M:=hCall.2
  have hFinish:=trig_finish_steps A tape mid hMidPc hMidS
  have hRun:runFrom trigProgram A tape s (7+(L+2))=trigFinish mid:=by
    rw [runFrom_add,hPrefix,runFrom_add]
    exact hFinish
  have hCost:12*(J-1)+15=7+(L+2):=by dsimp [L];omega
  rw [hCost,hRun]
  exact hMidNat

end SchurFormal.SamplerTrigVM
