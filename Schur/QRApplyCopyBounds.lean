module
public import Schur.QRApplySetupBounds
public import Schur.StructuralCallBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem apply_copy_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (initial s : MachineState applyProgram) (b width w y work M : ℕ)
    (hlayout : ApplyLayout width w y work) (h : ApplyCopyReady initial s b width w y work)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤24*width+7 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom applyProgram A tape s (24*width+7)).naturals r≤M := by
  let c := applyCopyConfig width y work
  let q := runFrom applyProgram A tape s (24*width+5)
  have hq := apply_copy_call applyFallback A tape s c h.pc h.context.status
    h.input3 h.input4 h.input5 h.input6 h.input7 h.input8 h.input9 h.input10 h.input11 h.input12
    (apply_copy_separated width w y work hlayout) (by simpa [c,applyCopyConfig] using hlayout.positive)
  have cq : ApplyContext q b width w y work := apply_context_call s q b width w y work h.context hq.1
  have input : Inputs (projectState (applyCopyEmbedding applyFallback).toRegisterEmbedding 0 s) c :=
    ⟨h.context.status,h.input3,h.input4,h.input5,h.input6,h.input7,h.input8,h.input9,h.input10,h.input11,h.input12⟩
  have targetEnd : c.target+2*c.targetStride*(c.targetRow+c.rows)≤M := by
    have hw:=hlayout.vector_before_workspace
    have hy:=hlayout.column_before_vector
    dsimp [c,applyCopyConfig]
    simp only [Nat.zero_add]
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    omega
  have cb := linked_copy_natural_bounds (applyCopyEmbedding applyFallback) (fun _ h => h)
    A tape s c M h.pc input hM hNat
    (by simpa [c,applyCopyConfig] using hlayout.positive) targetEnd
  have nq : ∀ r,q.naturals r≤M := by simpa only [q,applyProgram,c,applyCopyConfig,Nat.reduceMul,Nat.reduceAdd] using cb.2
  have first : ∀ t,t≤24*width+5 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32) := by
    intro t ht r
    have lower := cb.1 t (by simpa only [c,applyCopyConfig,Nat.reduceMul,Nat.reduceAdd] using ht) r
    exact lower.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have last : ∀ t,t≤2 → ∀ r,(runFrom applyProgram A tape q t).naturals r≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape q M hM nq t (by omega)
  have all := prefix_naturals_append A tape s q (24*width+5) 2 (M^(2^32)) rfl first last
  have finalRun : runFrom applyProgram A tape s (24*width+7)=applyFinish q := by
    rw [show 24*width+7=(24*width+5)+2 by omega,runFrom_add]
    exact applyFinish_steps A tape q hq.2.1 cq.status
  constructor
  · intro t ht r
    exact all t (by omega) r
  · rw [finalRun]
    exact applyFinish_naturals q M nq

end SchurFormal.QRApplyVM
