module
public import Schur.QRFactorTailControl
public import Schur.QRFactorColumnFrames
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.CopyVM SchurFormal.QRUnitVM
open SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem factor_unit_complex (width base : ℕ) (memory : ℕ→BinaryFloat) (i : Fin width) :
    unitVector width memory base i=memoryComplex memory base 1 i.val 0 := by
  have he : base+2*i.val=address base 1 i.val 0 := by unfold address;ring
  change (⟨realValue (memory (base+2*i.val)),realValue (memory (base+2*i.val+1))⟩ : ℂ)=_
  rw [he]
  rfl

theorem factor_column_copy_outside (width rbase scratch k a : ℕ)
    (ha : a<scratch ∨ scratch+2*width≤a) :
    CopyOutside (factorColumnConfig width rbase scratch k) a := by
  intro i hi j hj
  have hi0 : i<width := hi
  have hj0 : j<1 := hj
  have jzero : j=0 := by omega
  have he : targetAddress (factorColumnConfig width rbase scratch k) i j=scratch+2*i := by
    simp [targetAddress,factorColumnConfig,address,jzero,Nat.mul_comm,Nat.add_comm]
  rw [he]
  constructor <;> omega

structure FactorUnitReady (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ) (k : Fin width) : Prop where
  context : FactorContext current b width input rbase ubase scratch
  storage : StorageInvariant current
  pc : current.pc=320
  leading : current.naturals 53=k.val
  bits : current.usedBits=initial.usedBits
  input16 : current.naturals 16=width
  input17 : current.naturals 17=scratch
  input18 : current.naturals 18=factorWBase width scratch
  input19 : current.naturals 19=k.val
  vector : unitVector width current.memory scratch=
    qrTailPart k (qrColumn (factorMemoryMatrix width initial.memory rbase) k)
  rMatrix : factorMemoryMatrix width current.memory rbase=factorMemoryMatrix width initial.memory rbase
  uMatrix : factorMemoryMatrix width current.memory ubase=factorMemoryMatrix width initial.memory ubase
  memory : ∀ a,(a<scratch ∨ scratch+2*width≤a) → current.memory a=initial.memory a

theorem factor_prepare_unit {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ) (k : Fin width)
    (hc : FactorContext s b width input rbase ubase scratch) (hi : StorageInvariant s)
    (hpc : s.pc=190) (hk : s.naturals 53=k.val)
    (hr : rbase+2*width*width≤scratch) (hu : ubase+2*width*width≤scratch) :
    FactorUnitReady s (runFrom factorProgram A tape s (24*width+8*k.val+28))
      b width input rbase ubase scratch k := by
  let p := factorColumnStart s
  have cp : FactorContext p b width input rbase ubase scratch :=
    factorColumnStart_context s b width input rbase ubase scratch hc
  let c := factorColumnConfig width rbase scratch k.val
  have pi : Inputs (projectState (factorColumnCopyEmbedding factorFallback).toRegisterEmbedding 0 p) c := by
    constructor
    · exact cp.status
    · change p.naturals 3=width
      simp [p,factorColumnStart,hc.order]
    · change p.naturals 4=1
      simp [p,factorColumnStart]
    · change p.naturals 5=rbase
      simp [p,factorColumnStart,hc.rBase]
    · change p.naturals 6=scratch
      simp [p,factorColumnStart,hc.xBase]
    · change p.naturals 7=width
      simp [p,factorColumnStart,hc.order]
    · change p.naturals 8=1
      simp [p,factorColumnStart]
    · change p.naturals 9=0
      simp [p,factorColumnStart]
    · change p.naturals 10=k.val
      simp [p,factorColumnStart,hk]
    · change p.naturals 11=0
      simp [p,factorColumnStart]
    · change p.naturals 12=0
      simp [p,factorColumnStart]
  have sep : Separated c := by
    apply separated_of_disjoint_intervals c
      (by dsimp [c,factorColumnConfig];omega) (by simp [c,factorColumnConfig])
    left
    simpa [c,factorColumnConfig] using hr
  let q := runFrom factorProgram A tape p (24*width+5)
  have hq := factor_copy_call (factorColumnCopyEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h => h)
    A tape p c rfl pi sep (by simp [c,factorColumnConfig])
  have qframe : FactorCallFrame p q := hq.1
  have cq : FactorContext q b width input rbase ubase scratch :=
    factor_context_call p q b width input rbase ubase scratch cp hq.1
  have qk : q.naturals 53=k.val := by
    rw [qframe.naturals 53 (by decide)]
    simpa [p,factorColumnStart] using hk
  have qx : unitVector width q.memory scratch=
      qrColumn (factorMemoryMatrix width s.memory rbase) k := by
    ext i
    change unitVector width q.memory scratch i=memoryComplex s.memory rbase width i.val k.val
    rw [factor_unit_complex]
    have hv := hq.2.2.1 i (⟨0,by change (0 : ℕ)<1;decide⟩ : Fin c.cols)
    simpa only [c,factorColumnConfig,Nat.zero_add,Nat.add_zero,p,factorColumnStart,q] using hv
  let r := factorTailStart q b
  have cr : FactorContext r b width input rbase ubase scratch :=
    factorTailStart_context q b width input rbase ubase scratch cq
  have r3 : (projectState (factorTailZeroEmbedding factorFallback).toRegisterEmbedding 0 r).naturals 3=2*k.val := by
    change r.naturals 3=_
    simp [r,factorTailStart,qk,Nat.mul_comm]
  have r4 : (projectState (factorTailZeroEmbedding factorFallback).toRegisterEmbedding 0 r).naturals 4=scratch := by
    change r.naturals 4=_
    simp [r,factorTailStart,cq.xBase]
  let z := runFrom factorProgram A tape r (4*(2*k.val)+3)
  have hz := factor_fill_call (factorTailZeroEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h => h)
    A tape r (2*k.val) scratch rfl cr.status r3 r4
  have cz : FactorContext z b width input rbase ubase scratch :=
    factor_context_call r z b width input rbase ubase scratch cr hz.1
  have zk : z.naturals 53=k.val := by
    rw [hz.1.naturals 53 (by decide)]
    simpa [r,factorTailStart] using qk
  let out := factorUnitStart z
  have co : FactorContext out b width input rbase ubase scratch :=
    factorUnitStart_context z b width input rbase ubase scratch cz
  have exec : runFrom factorProgram A tape s (24*width+8*k.val+28)=out := by
    rw [show 24*width+8*k.val+28=11+((24*width+5)+(4+((4*(2*k.val)+3)+5))) by omega,
      Operational.runFrom_add,
      factor_column_start_steps A tape s width k.val hpc hc.status hc.order hk k.isLt hc.zero hc.one,
      Operational.runFrom_add,Operational.runFrom_add,
      factor_tail_start_steps A tape q b hq.2.1 cq.status cq.precision cq.zero cq.two,
      Operational.runFrom_add,Operational.runFrom_add]
    exact factor_unit_start_steps A tape z hz.2.1 cz.status cz.zero
  have zmem (a : ℕ) : z.memory a=
      if scratch≤a ∧ a<scratch+2*k.val then roundBits b 0 else q.memory a := hz.2.2 a
  have outside (a : ℕ) (ha : a<scratch ∨ scratch+2*width≤a) : out.memory a=s.memory a := by
    change z.memory a=s.memory a
    rw [zmem,ite_eq_right (by have hh := k.isLt;omega)]
    exact hq.2.2.2 a (factor_column_copy_outside width rbase scratch k.val a ha)
  have vector : unitVector width out.memory scratch=
      qrTailPart k (qrColumn (factorMemoryMatrix width s.memory rbase) k) := by
    ext i
    by_cases hik : k.val ≤ i.val
    · have hki : k ≤ i := hik
      have re : z.memory (scratch+2*i.val)=q.memory (scratch+2*i.val) := by
        rw [zmem,ite_eq_right (by omega)]
      have im : z.memory (scratch+2*i.val+1)=q.memory (scratch+2*i.val+1) := by
        rw [zmem,ite_eq_right (by omega)]
      have hv : unitVector width z.memory scratch i=unitVector width q.memory scratch i := by
        change (⟨realValue (z.memory (scratch+2*i.val)),realValue (z.memory (scratch+2*i.val+1))⟩ : ℂ)=_
        rw [re,im]
        rfl
      change unitVector width z.memory scratch i=_
      rw [hv,qx]
      simp [qrTailPart,hik,hki]
    · have hki : ¬k ≤ i := hik
      have re : z.memory (scratch+2*i.val)=roundBits b 0 := by
        rw [zmem,ite_eq_left (by omega)]
      have im : z.memory (scratch+2*i.val+1)=roundBits b 0 := by
        rw [zmem,ite_eq_left (by omega)]
      change (⟨realValue (z.memory (scratch+2*i.val)),realValue (z.memory (scratch+2*i.val+1))⟩ : ℂ)=_
      rw [re,im]
      simp [qrTailPart,hik,hki,roundBits,realValue,floatZero]
      rfl
  have rm : factorMemoryMatrix width out.memory rbase=factorMemoryMatrix width s.memory rbase := by
    apply factor_matrix_of_memory_eq
    intro a hlo hhi
    exact outside a (Or.inl (by omega))
  have um : factorMemoryMatrix width out.memory ubase=factorMemoryMatrix width s.memory ubase := by
    apply factor_matrix_of_memory_eq
    intro a hlo hhi
    exact outside a (Or.inl (by omega))
  have io : StorageInvariant out := by rw [← exec];exact runFrom_storageInvariant _ A tape s hi _
  rw [exec]
  exact ⟨co,io,rfl,by simpa [out,factorUnitStart] using zk,
    hz.1.usedBits.trans hq.1.usedBits,
    by simp [out,factorUnitStart,cz.order],by simp [out,factorUnitStart,cz.xBase],
    by simp [out,factorUnitStart,cz.wBase],by simp [out,factorUnitStart,zk],
    vector,rm,um,outside⟩

end SchurFormal.QRFactorVM
