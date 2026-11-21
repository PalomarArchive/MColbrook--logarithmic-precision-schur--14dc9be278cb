module
public import Schur.QRTriangularMaskPrepare
public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure TriMaskReturn (initial current : MachineState triMaskProgram)
    (b width base marker t : ℕ) : Prop where
  context : TriMaskContext current b width base marker t
  pc : current.pc=150
  bits : current.usedBits=initial.usedBits
  matrix : ∀ i j : Fin width,memoryComplex current.memory base width i.val j.val=
    qrLowerMask t (fun u v : Fin width => memoryComplex initial.memory base width u.val v.val) i j
  memory : ∀ a,TriMaskOutside width base marker a → current.memory a=initial.memory a

theorem triMask_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram) (b width base marker t : ℕ)
    (hb : 2≤b) (ht : t≤width) (hsep : base+2*width*width≤marker)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hbase : s.naturals 17=base)
    (hmarker : s.naturals 18=marker) (hprefix : s.naturals 19=t) :
    TriMaskReturn s (runFrom triMaskProgram A tape s (10*width^2+12*width+4*t+38))
      b width base marker t := by
  let p := runFrom triMaskProgram A tape s (4*width+4*t+29)
  have h := triMask_prepare A tape s b width base marker t hb ht hsep
    hpc hs hp hw hbase hmarker hprefix
  let q := runFrom triMaskProgram A tape p ((10*width+8)*width+7)
  have hq := triMask_core_call triMaskFallback A tape p b width base marker t
    (fun u v : Fin width => memoryComplex s.memory base width u.val v.val)
    h.pc h.context.status h.context.precision h.input0 h.input3 h.input4
    (Or.inr hsep) h.markers h.matrix
  have cq := triMask_context_call p q b width base marker t h.context hq.1
  have exec : runFrom triMaskProgram A tape s (10*width^2+12*width+4*t+38)=triMaskFinish q := by
    rw [show 10*width^2+12*width+4*t+38=(4*width+4*t+29)+(((10*width+8)*width+7)+2) by ring,
      Operational.runFrom_add,Operational.runFrom_add]
    exact triMask_finish_steps A tape q hq.2.1 cq.status
  have mem (a : ℕ) (ha : TriMaskOutside width base marker a) :
      (triMaskFinish q).memory a=s.memory a := by
    exact (hq.2.2.2 a ha.1).trans (h.scratch a ha.2)
  have ctx : TriMaskContext (triMaskFinish q) b width base marker t :=
    ⟨cq.status,cq.precision,cq.order,cq.matrixBase,cq.markerBase,cq.through,
      cq.zero,cq.one,cq.widthCount,cq.prefixCount⟩
  rw [exec]
  exact ⟨ctx,rfl,hq.1.usedBits.trans h.bits,hq.2.2.1,mem⟩

theorem triMask_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram) (b width base marker t : ℕ)
    (hb : 2≤b) (ht : t≤width) (hsep : base+2*width*width≤marker)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hbase : s.naturals 17=base)
    (hmarker : s.naturals 18=marker) (hprefix : s.naturals 19=t) :
    ∀ i<10*width^2+12*width+4*t+38,
      (runFrom triMaskProgram A tape s i).pc≠150 := by
  have h := triMask_entry_return A tape s b width base marker t hb ht hsep
    hpc hs hp hw hbase hmarker hprefix
  exact runFrom_prefix_avoids_halt A tape s _ h.context.status 150 0 triMask_code_150

theorem triMask_steps_bound (width t : ℕ) (ht : t≤width) :
    10*width^2+12*width+4*t+38≤64*(width+1)^2 := by
  nlinarith [sq_nonneg (width : ℤ)]

end SchurFormal.QRTriMaskVM
