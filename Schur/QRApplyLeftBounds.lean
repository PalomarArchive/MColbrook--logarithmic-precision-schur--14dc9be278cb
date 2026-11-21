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
set_option maxHeartbeats 1200000

theorem apply_left_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState applyProgram) (b width w y work M : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤16*width+26 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom applyProgram A tape s (16*width+26)).naturals r≤M := by
  let p := applyInitialize s
  have cp : ApplyContext p b width w y work :=
    apply_initialize_context s b width w y work hs hp hm hw hy hwork
  have np : ∀ r,p.naturals r≤M := apply_initialize_naturals s width work M hm hwork hM hNat hend
  have ip : StorageInvariant p := applyInitialize_storage s hstorage
  have fit := runFrom_storageFits applyProgram A tape p ip 0 b cp.precision
  have p3 : p.naturals 3=width := by simp [p,applyInitialize,hm]
  have p4 : p.naturals 4=w := by simp [p,applyInitialize,hw]
  have p5 : p.naturals 5=2 := by simp [p,applyInitialize]
  have p6 : p.naturals 6=work := by simp [p,applyInitialize,hwork]
  have p7 : p.naturals 7=2 := by simp [p,applyInitialize]
  have p8 : p.naturals 8=1 := by simp [p,applyInitialize]
  let q := runFrom applyProgram A tape p (16*width+5)
  have hq := apply_reverseW_call applyFallback A tape p b width w work hb rfl cp.status cp.precision
    p3 p4 p5 p6 p7 p8 (by decide) (apply_reverseW_disjoint width w y work hlayout)
    (fun _ _ => fit.2.2 _)
  have cq : ApplyContext q b width w y work := apply_context_call p q b width w y work cp hq.1
  have sourceEnd : w+2*width+1≤M := by
    have hvec := hlayout.vector_before_workspace
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    omega
  have targetEnd : work+2*width+1≤M := by
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    omega
  have rb := linked_qr_reverse_natural_bounds (applyReverseWEmbedding applyFallback) (fun _ h => h)
    A tape p b width w 2 work 2 1 M rfl cp.status cp.precision p3 p4 p5 p6 p7 p8
    hM np sourceEnd targetEnd
  have nq : ∀ r,q.naturals r≤M := by simpa only [q,applyProgram,reverseCost,show ¬(1:ℕ)=0 by decide,ite_false] using rb.2
  have revPrefix : ∀ t,t≤16*width+5 → ∀ r,(runFrom applyProgram A tape p t).naturals r≤M^(2^32) := by
    intro t ht r
    have hpre : (runFrom applyProgram A tape p t).naturals r≤M^(2^16) := by
      exact rb.1 t (by simpa only [reverseCost,show ¬(1:ℕ)=0 by decide,ite_false] using ht) r
    exact hpre.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ey := applyYStart_steps A tape q hq.2.1 cq.status cq.zero
  have initialRun : runFrom applyProgram A tape s 14=p := apply_initialize_steps A tape s hpc hs
  have firstPrefix : ∀ t,t≤14 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape s M hM hNat t (by omega)
  have yPrefix : ∀ t,t≤7 → ∀ r,(runFrom applyProgram A tape q t).naturals r≤M^(2^32) :=
    fun t ht => apply_control_prefix_naturals A tape q M hM nq t (by omega)
  have rest := prefix_naturals_append A tape p q (16*width+5) 7 (M^(2^32)) rfl revPrefix yPrefix
  have all := prefix_naturals_append A tape s p 14 ((16*width+5)+7) (M^(2^32)) initialRun firstPrefix rest
  have finalRun : runFrom applyProgram A tape s (16*width+26)=applyYStart q := by
    rw [show 16*width+26=14+((16*width+5)+7) by omega,runFrom_add,initialRun,runFrom_add]
    exact ey
  constructor
  · intro t ht r
    exact all t (by omega) r
  · rw [finalRun]
    exact applyYStart_naturals q M nq

end SchurFormal.QRApplyVM
