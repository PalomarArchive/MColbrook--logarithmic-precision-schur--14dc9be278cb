module
public import Schur.QRFactorInitialControl
public import Schur.QRFactorColumnFrames
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.CopyVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem factor_input_copy_outside (width input rbase a : ℕ)
    (ha : a<rbase ∨ rbase+2*width*width≤a) :
    CopyOutside (factorInputConfig width input rbase) a := by
  intro i hi j hj
  have hi0 : i<width := hi
  have hj0 : j<width := hj
  have hb := address_bounds (base:=rbase) hi0 hj0
  have hn : a≠address rbase width i j ∧ a≠address rbase width i j+1 := by
    constructor <;> omega
  simpa only [targetAddress,factorInputConfig,Nat.zero_add] using hn

structure FactorInitialReturn (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ) : Prop where
  context : FactorContext current b width input rbase ubase scratch
  storage : StorageInvariant current
  pc : current.pc=190
  leading : current.naturals 53=0
  bits : current.usedBits=initial.usedBits
  rMatrix : factorMemoryMatrix width current.memory rbase=factorMemoryMatrix width initial.memory input
  uMatrix : factorMemoryMatrix width current.memory ubase=1
  memory : ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
    (a<ubase ∨ ubase+2*width*width≤a) → current.memory a=initial.memory a

theorem factor_initialization {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ) (hb : 2≤b)
    (hir : input+2*width*width≤rbase) (hru : rbase+2*width*width≤ubase)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 48=width) (hinput : s.naturals 49=input)
    (hr : s.naturals 50=rbase) (hu : s.naturals 51=ubase) (hw : s.naturals 52=scratch)
    (hi : StorageInvariant s) :
    FactorInitialReturn s (runFrom factorProgram A tape s (28*width^2+9*width+42))
      b width input rbase ubase scratch := by
  let p := factorInitialize s
  have cp := factor_initialize_context s b width input rbase ubase scratch hs hp hm hinput hr hu hw
  let c := factorInputConfig width input rbase
  have csep : Separated c := by
    apply separated_of_disjoint_intervals c (by simp [c,factorInputConfig]) (by simp [c,factorInputConfig])
    left
    simpa [c,factorInputConfig] using hir
  let ct := (20*width+4)*width+5
  let q := runFrom factorProgram A tape p ct
  have hq := factor_copy_call (factorInputCopyEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h => h)
    A tape p c rfl (factor_initialize_inputs s width input rbase hs hm hinput hr)
    csep (by simp [c,factorInputConfig])
  have cq := factor_context_call p q b width input rbase ubase scratch cp hq.1
  have qR : factorMemoryMatrix width q.memory rbase=factorMemoryMatrix width s.memory input := by
    ext i j
    have hv := hq.2.2.1 i j
    simpa only [c,factorInputConfig,Nat.zero_add,p,factorInitialize,q,ct,factorMemoryMatrix] using hv
  let r := factorZeroStart q b
  have cr := factorZeroStart_context q b width input rbase ubase scratch cq
  have r3 : (projectState (factorZeroIdentityEmbedding factorFallback).toRegisterEmbedding 0 r).naturals 3=
      2*width*width := by
    change r.naturals 3=_
    simp [r,factorZeroStart,cq.order]
    ring
  have r4 : (projectState (factorZeroIdentityEmbedding factorFallback).toRegisterEmbedding 0 r).naturals 4=
      ubase := by
    change r.naturals 4=_
    simp [r,factorZeroStart,cq.uBase]
  let z := runFrom factorProgram A tape r (4*(2*width*width)+3)
  have hz := factor_fill_call (factorZeroIdentityEmbedding factorFallback)
    (by intro i;change 0+i.val=i.val;omega) (fun _ h => h)
    A tape r (2*width*width) ubase rfl cr.status r3 r4
  have cz := factor_context_call r z b width input rbase ubase scratch cr hz.1
  let u := factorIdentityStart z b
  have cu := factorIdentityStart_context z b width input rbase ubase scratch cz
  have u3 : u.naturals 3=width := by simp [u,factorIdentityStart,cz.order]
  have u4 : u.naturals 4=ubase := by simp [u,factorIdentityStart,cz.uBase]
  have u5 : u.naturals 5=2*(width+1) := by simp [u,factorIdentityStart,cz.order,Nat.mul_comm]
  let v := runFrom factorProgram A tape u (5*width+3)
  have hv := factor_identity_call A tape u width ubase rfl cu.status u3 u4 u5
  have cv := factor_context_call u v b width input rbase ubase scratch cu hv.1
  let out := factorLoopStart v
  have co := factorLoopStart_context v b width input rbase ubase scratch cv
  have exec : runFrom factorProgram A tape s (28*width^2+9*width+42)=out := by
    rw [show 28*width^2+9*width+42=
      18+(ct+(5+((4*(2*width*width)+3)+(6+((5*width+3)+2))))) by dsimp [ct];ring,
      Operational.runFrom_add,factor_initialize_steps A tape s hpc hs,
      Operational.runFrom_add,Operational.runFrom_add,
      factor_zero_start_steps A tape q b hq.2.1 cq.status cq.precision cq.zero cq.two,
      Operational.runFrom_add,Operational.runFrom_add,
      factor_identity_start_steps A tape z b hz.2.1 cz.status cz.precision cz.zero cz.one cz.two,
      Operational.runFrom_add,Operational.runFrom_add]
    exact factor_loop_start_steps A tape v hv.2.1 cv.status cv.zero
  have zmem (a : ℕ) : z.memory a=
      if ubase≤a ∧ a<ubase+2*width*width then roundBits b 0 else q.memory a := by
    exact hz.2.2 a
  have vmem (a : ℕ) : v.memory a=
      if ∃ j,j<width ∧ a=ubase+2*(width+1)*j then roundBits b 1 else z.memory a := by
    exact hv.2.2 a
  have outsideU (a : ℕ) (ha : a<ubase ∨ ubase+2*width*width≤a) : v.memory a=q.memory a := by
    rw [vmem,ite_eq_right (by
      rintro ⟨j,hj,he⟩
      have bd := address_bounds (base:=ubase) hj hj
      have had : ubase+2*(width+1)*j=address ubase width j j := by unfold address;ring
      rw [had] at he
      omega),zmem,ite_eq_right (by omega)]
  have outR : factorMemoryMatrix width out.memory rbase=factorMemoryMatrix width s.memory input := by
    have keep : factorMemoryMatrix width v.memory rbase=factorMemoryMatrix width q.memory rbase := by
      apply factor_matrix_of_memory_eq
      intro a hlo hhi
      exact outsideU a (Or.inl (by omega))
    exact keep.trans qR
  have outU : factorMemoryMatrix width out.memory ubase=1 := by
    apply factor_identity_memory width ubase z.memory v.memory (roundBits b 1)
    · simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0
    · intro a hlo hhi
      rw [zmem,ite_eq_left ⟨hlo,hhi⟩]
      simp [roundBits,realValue,floatZero]
    · exact vmem
  have mem (a : ℕ) (ha : a<rbase ∨ rbase+2*width*width≤a)
      (hua : a<ubase ∨ ubase+2*width*width≤a) : out.memory a=s.memory a := by
    exact (outsideU a hua).trans
      (hq.2.2.2 a (factor_input_copy_outside width input rbase a ha))
  have io : StorageInvariant out := by rw [← exec];exact runFrom_storageInvariant _ A tape s hi _
  rw [exec]
  exact ⟨co,io,rfl,by simp [out,factorLoopStart],
    hv.1.usedBits.trans (hz.1.usedBits.trans hq.1.usedBits),outR,outU,mem⟩

end SchurFormal.QRFactorVM
