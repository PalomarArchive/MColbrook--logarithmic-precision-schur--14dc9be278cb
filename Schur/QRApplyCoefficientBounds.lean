module
public import Schur.QRApplySetupBounds
public import Schur.QRLinkedDotBounds
public import Schur.QRLinkedScalarBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRCoefficientVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem apply_coefficient_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (initial s : MachineState applyProgram) (b width w y work M : ℕ) (hb : 2≤b) (hm : 1≤width)
    (h : ApplyDotReady initial s b width w y work)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤24*width+21 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom applyProgram A tape s (24*width+21)).naturals r≤M := by
  let q := runFrom applyProgram A tape s (24*width+9)
  have hq := apply_dot_call applyFallback A tape s b width work (applyRightBase width work)
    (QRAxpyVM.axpyBufferVector width initial.memory w 2)
    (QRAxpyVM.axpyBufferVector width initial.memory y (2*width))
    h.pc h.context.status h.context.precision h.input0 h.input3 h.input4 h.left h.right
  have cq : ApplyContext q b width w y work := apply_context_call s q b width w y work h.context hq.1
  have db := linked_qr_dot_natural_bounds (applyDotEmbedding applyFallback) (fun _ h => h)
    A tape s b width work (applyRightBase width work) M h.pc h.context.status h.context.precision
    h.input0 h.input3 h.input4 hm hM hNat (by unfold applyWorkspaceEnd applyOutBase at hend;omega)
  have nq : ∀ r,q.naturals r≤M := db.2
  have dotPrefix : ∀ t,t≤24*width+9 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32) := by
    intro t ht r
    exact (db.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  let p := applyCoefficientStart q
  have cp : ApplyContext p b width w y work := applyCoefficientStart_context q b width w y work cq
  have ep : runFrom applyProgram A tape q 2=p := applyCoefficientStart_steps A tape q hq.2.1 cq.status
  have np : ∀ r,p.naturals r≤M := applyCoefficientStart_naturals q M nq
  have iq := runFrom_storageInvariant applyProgram A tape s h.storage (24*width+9)
  have ip : StorageInvariant p := applyCoefficientStart_storage q iq
  have fit := runFrom_storageFits applyProgram A tape p ip 0 b cp.precision
  let r := runFrom applyProgram A tape p 2
  have hr := apply_coefficient_call applyFallback A tape p b hb rfl cp.status cp.precision
    (fit.2.1 10) (fit.2.1 11)
  have cr : ApplyContext r b width w y work := apply_context_call p r b width w y work cp hr.1
  let u := projectState (applyCoefficientEmbedding applyFallback).toRegisterEmbedding 0 p
  have sourceFinish : (runFrom coefficientProgram A tape u 2).status=.running := by
    rw [coefficient_entry_steps A tape u b rfl cp.status cp.precision]
    exact cp.status
  have cb := linked_qr_coefficient_natural_bounds (applyCoefficientEmbedding applyFallback)
    (fun _ h => h) A tape p 2 M rfl sourceFinish np
  have nr : ∀ a,r.naturals a≤M := cb.2
  have pPrefix : ∀ t,t≤2 → ∀ a,(runFrom applyProgram A tape p t).naturals a≤M^(2^32) := by
    intro t ht a
    exact (cb.1 t ht a).trans (Nat.le_self_pow (by decide) M)
  have middlePrefix : ∀ t,t≤2 → ∀ a,(runFrom applyProgram A tape q t).naturals a≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape q M hM nq t (by omega)
  have lastPrefix : ∀ t,t≤8 → ∀ a,(runFrom applyProgram A tape r t).naturals a≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape r M hM nr t (by omega)
  have tailBounds := prefix_naturals_append A tape p r 2 8 (M^(2^32)) rfl pPrefix lastPrefix
  have afterDot := prefix_naturals_append A tape q p 2 (2+8) (M^(2^32)) ep middlePrefix tailBounds
  have all := prefix_naturals_append A tape s q (24*width+9) (2+(2+8)) (M^(2^32)) rfl dotPrefix afterDot
  have finalRun : runFrom applyProgram A tape s (24*width+21)=applyAxpyStart r := by
    rw [show 24*width+21=(24*width+9)+(2+(2+8)) by omega,runFrom_add,runFrom_add,ep,runFrom_add]
    exact applyAxpyStart_steps A tape r hr.2.1 cr.status cr.zero
  constructor
  · intro t ht a
    exact all t (by omega) a
  · rw [finalRun]
    exact applyAxpyStart_naturals r M nr

end SchurFormal.QRApplyVM
