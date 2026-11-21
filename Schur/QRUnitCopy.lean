module

public import Schur.QRUnitPrefix

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRAxpyVM
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitCopyLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

structure UnitCachedInput (s : MachineState unitProgram) (b width : ℕ)
    (x : EuclideanSpace ℂ (Fin width)) (k : Fin width) : Prop where
  norm : realValue (s.reals 16)=qrRoundedNorm b (List.ofFn (ofLp x))
  leading : (⟨realValue (s.reals 17),realValue (s.reals 18)⟩ : ℂ)=x k
  phase : qrRoundedNorm b (List.ofFn (ofLp x))≠0 →
    (⟨realValue (s.reals 19),realValue (s.reals 20)⟩ : ℂ)=qrRoundedPhase b (x k)

theorem unit_cached_call (s t : MachineState unitProgram) (b width : ℕ)
    (x : EuclideanSpace ℂ (Fin width)) (k : Fin width)
    (h : UnitCachedInput s b width x k) (hf : UnitCallFrame unitFallback s t) :
    UnitCachedInput t b width x k := by
  constructor
  · rw [hf.reals 16 (by decide)]
    exact h.norm
  · rw [hf.reals 17 (by decide),hf.reals 18 (by decide)]
    exact h.leading
  · intro hn
    rw [hf.reals 19 (by decide),hf.reals 20 (by decide)]
    exact h.phase hn

theorem unit_cached_copyStart (s : MachineState unitProgram) (b width : ℕ)
    (x : EuclideanSpace ℂ (Fin width)) (k : Fin width)
    (h : UnitCachedInput s b width x k) :
    UnitCachedInput (unitCopyStart s) b width x k := by
  rcases h with ⟨hn,hl,hp⟩
  constructor
  · simpa [unitCopyStart] using hn
  · simpa [unitCopyStart] using hl
  · simpa [unitCopyStart] using hp

theorem unit_cached_leadingStart (s : MachineState unitProgram) (b width : ℕ)
    (x : EuclideanSpace ℂ (Fin width)) (k : Fin width)
    (h : UnitCachedInput s b width x k) :
    UnitCachedInput (unitLeadingStart s) b width x k := by
  rcases h with ⟨hn,hl,hp⟩
  constructor
  · simpa [unitLeadingStart] using hn
  · simpa [unitLeadingStart] using hl
  · simpa [unitLeadingStart] using hp

theorem unit_cached_pc (s : MachineState unitProgram) (b width : ℕ)
    (x : EuclideanSpace ℂ (Fin width)) (k : Fin width)
    (h : UnitCachedInput s b width x k) (pc : Fin 251) :
    UnitCachedInput {s with pc:=pc} b width x k := ⟨h.norm,h.leading,h.phase⟩

theorem unit_copy_stage {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ)
    (k : Fin width) (x : EuclideanSpace ℂ (Fin width)) (hb : 2≤b)
    (hpc : s.pc=70) (hc : UnitContext s b width src dst k.val)
    (hcache : UnitCachedInput s b width x k)
    (hx : unitVector width s.memory src=x)
    (hd : QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hfit : ∀ j<width,fitsPrecision b (s.memory (src+2*j)) ∧
      fitsPrecision b (s.memory (src+2*j+1))) :
    let t := runFrom unitProgram A tape s (25*width+13)
    UnitContext t b width src dst k.val ∧ UnitCachedInput t b width x k ∧
      t.pc=120 ∧ unitVector width t.memory dst=x ∧ t.usedBits=s.usedBits ∧
      ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a := by
  let p := unitCopyStart s
  have cp := unitCopyStart_context s b width src dst k.val hc
  have hcp := unit_cached_copyStart s b width x k hcache
  have p3 : p.naturals 3=width := by simp [p,unitCopyStart,hc.width]
  have p4 : p.naturals 4=src := by simp [p,unitCopyStart,hc.src]
  have p5 : p.naturals 5=2 := by simp [p,unitCopyStart]
  have p6 : p.naturals 6=src := by simp [p,unitCopyStart,hc.src]
  have p7 : p.naturals 7=2 := by simp [p,unitCopyStart]
  have p8 : p.naturals 8=dst := by simp [p,unitCopyStart,hc.dst]
  have p9 : p.naturals 9=2 := by simp [p,unitCopyStart]
  have p0r : realValue (p.reals 0)=0 := by simp [p,unitCopyStart,hc.realZero]
  have p1r : realValue (p.reals 1)=0 := by simp [p,unitCopyStart,hc.realZero]
  let q := runFrom unitProgram A tape p (25*width+4)
  have hq := unit_copy_call unitFallback A tape p b width src dst hb rfl cp.status cp.precision
    p3 p4 p5 p6 p7 p8 p9 p0r p1r hd hfit
  have cq := unit_context_call p q b width src dst k.val cp hq.1
  have hcacheq := unit_cached_call p q b width x k hcp hq.1
  have hvec : unitVector width q.memory dst=x := by
    have hv := hq.2.2.1
    rw [unit_copy_vector,unit_copy_vector] at hv
    exact hv.trans hx
  have hexec : runFrom unitProgram A tape s (25*width+13)=q := by
    rw [show 25*width+13=9+(25*width+4) by omega,runFrom_add,
      unit_copy_start_steps A tape s hpc hc.status hc.zero hc.two]
  rw [hexec]
  exact ⟨cq,hcacheq,hq.2.1,hvec,hq.1.usedBits,hq.2.2.2⟩

end SchurFormal.QRUnitVM
