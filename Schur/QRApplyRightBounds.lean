module
public import Schur.QRApplySetupBounds
public import Schur.QRLinkedVectorBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRReverseVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem apply_right_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (initial s : MachineState applyProgram) (b width w y work M : ℕ) (hb : 2≤b)
    (hlayout : ApplyLayout width w y work) (h : ApplyLeftReady initial s b width w y work)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤15*width+9 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom applyProgram A tape s (15*width+9)).naturals r≤M := by
  have fits := runFrom_storageFits applyProgram A tape s h.storage 0 b h.context.precision
  let q := runFrom applyProgram A tape s (15*width+5)
  have hq := apply_reverseY_call applyFallback A tape s b width y (applyRightBase width work) hb
    h.pc h.context.status h.context.precision h.input3 h.input4 h.input5 h.input6 h.input7 h.input8
    (by have hm:=hlayout.positive;omega) (apply_reverseY_disjoint width w y work hlayout)
    (fun _ _ => fits.2.2 _)
  have cq : ApplyContext q b width w y work := apply_context_call s q b width w y work h.context hq.1
  have sourceEnd : y+(2*width)*width+1≤M := by
    have hvec := hlayout.vector_before_workspace
    have hcol := hlayout.column_before_vector
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    omega
  have targetEnd : applyRightBase width work+(2*width)*width+1≤M := by
    unfold applyWorkspaceEnd applyOutBase at hend
    omega
  have rb := linked_qr_reverse_natural_bounds (applyReverseYEmbedding applyFallback) (fun _ h => h)
    A tape s b width y (2*width) (applyRightBase width work) (2*width) 0 M
    h.pc h.context.status h.context.precision h.input3 h.input4 h.input5 h.input6 h.input7 h.input8
    hM hNat sourceEnd targetEnd
  have nq : ∀ r,q.naturals r≤M := by simpa only [q,applyProgram,reverseCost,ite_true] using rb.2
  have first : ∀ t,t≤15*width+5 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32) := by
    intro t ht r
    have lower : (runFrom applyProgram A tape s t).naturals r≤M^(2^16) :=
      rb.1 t (by simpa only [reverseCost,ite_true] using ht) r
    exact lower.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have last : ∀ t,t≤4 → ∀ r,(runFrom applyProgram A tape q t).naturals r≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape q M hM nq t (by omega)
  have all := prefix_naturals_append A tape s q (15*width+5) 4 (M^(2^32)) rfl first last
  have finalRun : runFrom applyProgram A tape s (15*width+9)=applyDotStart q := by
    rw [show 15*width+9=(15*width+5)+4 by omega,runFrom_add]
    exact applyDotStart_steps A tape q hq.2.1 cq.status cq.zero
  constructor
  · intro t ht r
    exact all t (by omega) r
  · rw [finalRun]
    exact applyDotStart_naturals q M nq

end SchurFormal.QRApplyVM
