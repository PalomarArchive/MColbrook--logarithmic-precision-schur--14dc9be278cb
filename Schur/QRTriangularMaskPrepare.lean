module
public import Schur.QRTriangularMaskControl
public import Schur.ExactRepresentation
public section
namespace SchurFormal.QRTriMaskVM
open SchurFormal.Operational SchurFormal.FillVM SchurFormal.MaskVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[expose] def TriMaskOutside (width base marker a : ℕ) : Prop :=
  (a<base ∨ base+2*width*width≤a) ∧ (a<marker ∨ marker+width+1≤a)

structure TriMaskCoreReady (initial current : MachineState triMaskProgram)
    (b width base marker t : ℕ) : Prop where
  context : TriMaskContext current b width base marker t
  pc : current.pc=80
  bits : current.usedBits=initial.usedBits
  input0 : current.naturals 0=width
  input3 : current.naturals 3=base
  input4 : current.naturals 4=marker
  markers : ∀ j<width,(realValue (current.memory (marker+j))=0 ↔ prefixMarkers t j=false)
  matrix : ∀ i j : Fin width,memoryComplex current.memory base width i.val j.val=
    memoryComplex initial.memory base width i.val j.val
  scratch : ∀ a,(a<marker ∨ marker+width+1≤a) → current.memory a=initial.memory a

theorem triMask_prepare {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState triMaskProgram) (b width base marker t : ℕ)
    (hb : 2≤b) (ht : t≤width) (hsep : base+2*width*width≤marker)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hbase : s.naturals 17=base)
    (hmarker : s.naturals 18=marker) (hprefix : s.naturals 19=t) :
    TriMaskCoreReady s (runFrom triMaskProgram A tape s (4*width+4*t+29))
      b width base marker t := by
  let p := triMaskInitialize s b
  have cp := triMask_initialize_context s b width base marker t hs hp hw hbase hmarker hprefix
  have p3 : p.naturals 3=width+1 := by simp [p,triMaskInitialize,hw]
  have p4 : p.naturals 4=marker := by simp [p,triMaskInitialize,hmarker]
  let q := runFrom triMaskProgram A tape p (4*(width+1)+3)
  have hq := triMask_fill_call triMaskFallback (triMaskZeroEmbedding triMaskFallback)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    (fun _ h => h) A tape p (width+1) marker rfl cp.status p3 p4
  have cq := triMask_context_call p q b width base marker t cp hq.1
  let r := triMaskOneStart q b
  have cr := triMask_one_start_context q b width base marker t cq
  have r3 : r.naturals 3=t+1 := by simp [r,triMaskOneStart,cq.prefixCount]
  have r4 : r.naturals 4=marker := by simp [r,triMaskOneStart,cq.markerBase]
  let z := runFrom triMaskProgram A tape r (4*(t+1)+3)
  have hz := triMask_fill_call triMaskFallback (triMaskOneEmbedding triMaskFallback)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    (fun _ h => h) A tape r (t+1) marker rfl cr.status r3 r4
  have cz := triMask_context_call r z b width base marker t cr hz.1
  let out := triMaskCoreStart z
  have cout := triMask_core_start_context z b width base marker t cz
  have exec : runFrom triMaskProgram A tape s (4*width+4*t+29)=out := by
    rw [show 4*width+4*t+29=7+((4*(width+1)+3)+(4+((4*(t+1)+3)+4))) by omega,
      Operational.runFrom_add,triMask_initialize_steps A tape s b hpc hs hp,
      Operational.runFrom_add,Operational.runFrom_add,
      triMask_one_start_steps A tape q b hq.2.1 cq.status cq.precision cq.zero,
      Operational.runFrom_add]
    exact triMask_core_start_steps A tape z hz.2.1 cz.status cz.zero
  have qmem (a : ℕ) : q.memory a=
      if marker≤a ∧ a<marker+(width+1) then roundBits b 0 else s.memory a := by
    exact hq.2.2 a
  have zmem (a : ℕ) : z.memory a=
      if marker≤a ∧ a<marker+(t+1) then roundBits b 1
      else if marker≤a ∧ a<marker+(width+1) then roundBits b 0 else s.memory a := by
    rw [show z.memory a=(if marker≤a ∧ a<marker+(t+1) then r.reals 0 else r.memory a) from hz.2.2 a]
    change (if marker≤a ∧ a<marker+(t+1) then roundBits b 1 else q.memory a)=_
    rw [qmem]
  have omem (a : ℕ) : out.memory a=z.memory a := rfl
  have outside (a : ℕ) (ha : a<marker ∨ marker+width+1≤a) :
      out.memory a=s.memory a := by
    rw [omem,zmem]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have markers (j : ℕ) (hj : j<width) :
      realValue (out.memory (marker+j))=0 ↔ prefixMarkers t j=false := by
    rw [omem,zmem]
    by_cases hlt : j≤t
    · rw [ite_eq_left (by omega)]
      have one : realValue (roundBits b 1)=1 := by
        simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0
      simp [one,prefixMarkers,hlt]
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      simp [roundBits,realValue,floatZero,prefixMarkers,hlt]
  have matrix (i j : Fin width) : memoryComplex out.memory base width i.val j.val=
      memoryComplex s.memory base width i.val j.val := by
    obtain ⟨hlo,hhi⟩ := address_bounds (base:=base) i.isLt j.isLt
    unfold memoryComplex
    rw [outside _ (Or.inl (by omega)),outside _ (Or.inl (by omega))]
  rw [exec]
  exact ⟨cout,rfl,hz.1.usedBits.trans hq.1.usedBits,
    by simp [out,triMaskCoreStart,cz.order],by simp [out,triMaskCoreStart,cz.matrixBase],
    by simp [out,triMaskCoreStart,cz.markerBase],markers,matrix,outside⟩

end SchurFormal.QRTriMaskVM
