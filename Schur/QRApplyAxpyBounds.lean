module
public import Schur.QRApplySetupBounds
public import Schur.QRLinkedVectorBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRAxpyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem apply_axpy_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (initial s : MachineState applyProgram) (b width w y work M : ℕ)
    (hlayout : ApplyLayout width w y work) (h : ApplyAxpyReady initial s b width w y work)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤25*width+15 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom applyProgram A tape s (25*width+15)).naturals r≤M := by
  have hw := scratchFrame_w_vector width w y work initial.memory s.memory hlayout h.scratch
  have hy := scratchFrame_y_vector width w y work initial.memory s.memory hlayout h.scratch
  have coeff : (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)=
      2*qrRoundedInner b (axpyBufferVector width s.memory w 2)
        (axpyBufferVector width s.memory y (2*width)) := by rw [hw,hy];exact h.coefficient
  let q := runFrom applyProgram A tape s (25*width+4)
  have hq := apply_axpy_call applyFallback A tape s b width w y (applyOutBase width work)
    h.pc h.context.status h.context.precision h.input3 h.input4 h.input5 h.input6 h.input7 h.input8 h.input9
    (apply_axpyW_disjoint width w y work hlayout) (apply_axpyY_disjoint width w y work hlayout) coeff
  have cq : ApplyContext q b width w y work := apply_context_call s q b width w y work h.context hq.1
  have wEnd : w+2*width+1≤M := by
    have hw:=hlayout.vector_before_workspace
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    omega
  have yEnd : y+(2*width)*width+1≤M := by
    have hw:=hlayout.vector_before_workspace
    have hy:=hlayout.column_before_vector
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    omega
  have ab := linked_qr_axpy_natural_bounds (applyAxpyEmbedding applyFallback) (fun _ h => h)
    A tape s b width w 2 y (2*width) (applyOutBase width work) 2 M
    h.pc h.context.status h.context.precision h.input3 h.input4 h.input5 h.input6 h.input7 h.input8 h.input9
    hM hNat wEnd yEnd hend
  have nq : ∀ r,q.naturals r≤M := ab.2
  have first : ∀ t,t≤25*width+4 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32) := by
    intro t ht r
    exact (ab.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have last : ∀ t,t≤11 → ∀ r,(runFrom applyProgram A tape q t).naturals r≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape q M hM nq t (by omega)
  have all := prefix_naturals_append A tape s q (25*width+4) 11 (M^(2^32)) rfl first last
  have finalRun : runFrom applyProgram A tape s (25*width+15)=applyCopyStart q := by
    rw [show 25*width+15=(25*width+4)+11 by omega,runFrom_add]
    exact applyCopyStart_steps A tape q hq.2.1 cq.status cq.zero
  constructor
  · intro t ht r
    exact all t (by omega) r
  · rw [finalRun]
    exact applyCopyStart_naturals q M nq

end SchurFormal.QRApplyVM
