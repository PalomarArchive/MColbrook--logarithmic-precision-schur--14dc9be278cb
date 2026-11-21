module
public import Schur.InverseQRCalls
public import Schur.QRChecked
public section
namespace SchurFormal.InverseQRVM
open SchurFormal.Operational SchurFormal.QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

structure InverseKernelReturn (initial current : MachineState inverseProgram)
    (b width input rbase ubase xbase scratch : ℕ) : Prop where
  context : InverseContext current b width input rbase ubase xbase scratch
  storage : StorageInvariant current
  pc : current.pc=2100
  bits : current.usedBits=initial.usedBits
  rMatrix : factorMemoryMatrix width current.memory rbase=qrHouseholderR b (factorMemoryMatrix width initial.memory input)
  leftMatrix : factorMemoryMatrix width current.memory ubase=(qrHouseholderStates b (factorMemoryMatrix width initial.memory input) width).2
  inverseMatrix : factorMemoryMatrix width current.memory xbase=inverseQR b (factorMemoryMatrix width initial.memory input)
  memory : ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
    (a<ubase ∨ ubase+2*width*width≤a) →
    (a<xbase ∨ xbase+2*width*width≤a) → FactorScratchOutside width scratch a →
    current.memory a=initial.memory a

theorem inverse_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (b width input rbase ubase xbase scratch : ℕ)
    (hb : 2≤b) (hm0 : 1≤width)
    (hir : input+2*width*width≤rbase) (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hux : ubase+2*width*width≤xbase)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (hdiag : ∀ i : Fin width,qrRoundedAbsSq b (qrHouseholderR b (factorMemoryMatrix width s.memory input) i i)≠0)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 64=width) (hi : s.naturals 65=input)
    (hr : s.naturals 66=rbase) (hu : s.naturals 67=ubase)
    (hx : s.naturals 68=xbase) (ht : s.naturals 69=scratch)
    (storage : StorageInvariant s) :
    ∃ steps≤8192*(width+1)^3,
      InverseKernelReturn s (runFrom inverseProgram A tape s steps) b width input rbase ubase xbase scratch := by
  let p:=inverseInitialize s
  have ep : runFrom inverseProgram A tape s 8=p:=inverse_initialize_steps A tape s hpc hs
  have cp:=inverse_initialize_context s b width input rbase ubase xbase scratch hs hp hw hi hr hu hx ht
  have ip : StorageInvariant p:=storage
  obtain ⟨fc,hfc,fq,fpc,ff,fr,fu,fmem⟩:=inverse_factor_call A tape p b width input rbase ubase scratch hb hm0 hir hru hus hsmall
    rfl cp.status cp.precision (by simp [p,inverseInitialize,hw]) (by simp [p,inverseInitialize,hi])
    (by simp [p,inverseInitialize,hr]) (by simp [p,inverseInitialize,hu]) (by simp [p,inverseInitialize,ht]) ip
  let q:=runFrom inverseProgram A tape p fc
  have cq : InverseContext q b width input rbase ubase xbase scratch:=inverse_call_context p q b width input rbase ubase xbase scratch cp fq
  let r:=inverseSolveStart q
  have er : runFrom inverseProgram A tape q 6=r:=inverse_solve_start_steps A tape q fpc cq.status ff cq.zero cq.one
  have cr:=inverse_solve_start_context q b width input rbase ubase xbase scratch cq
  have rMatrix : factorMemoryMatrix width r.memory rbase=qrHouseholderR b (factorMemoryMatrix width s.memory input):=fr
  have uMatrix : factorMemoryMatrix width r.memory ubase=(qrHouseholderStates b (factorMemoryMatrix width s.memory input) width).2:=fu
  have diag : ∀ i : Fin width,qrRoundedAbsSq b (MultiplyVM.memoryComplex r.memory rbase width i.val i.val)≠0 := by
    intro i
    change qrRoundedAbsSq b ((factorMemoryMatrix width r.memory rbase) i i)≠0
    rw [rMatrix]
    exact hdiag i
  obtain ⟨sc,hsc,st,tpc,tf,tr,tu,tx,tmem⟩:=inverse_solve_call A tape r b width rbase ubase xbase
    rfl cr.status cr.precision (by simp [r,inverseSolveStart,cq.order]) (by simp [r,inverseSolveStart,cq.rBase])
    (by simp [r,inverseSolveStart,cq.uBase]) (by simp [r,inverseSolveStart,cq.xBase]) (by omega) hux diag
  let t:=runFrom inverseProgram A tape r sc
  have ct : InverseContext t b width input rbase ubase xbase scratch:=inverse_call_context r t b width input rbase ubase xbase scratch cr st
  let out:=inverseFinish t
  have eo : runFrom inverseProgram A tape t 2=out:=inverse_finish_steps A tape t tpc ct.status ct.zero
  have eout : runFrom inverseProgram A tape s (8+(fc+(6+(sc+2))))=out := by
    rw [runFrom_add,ep,runFrom_add,runFrom_add,er,runFrom_add]
    exact eo
  have co : InverseContext out b width input rbase ubase xbase scratch := by
    constructor <;>simp [out,inverseFinish,ct.status,ct.precision,ct.order,ct.inputBase,
      ct.rBase,ct.uBase,ct.xBase,ct.scratchBase,ct.zero,ct.one]
    exact tf
  have io : StorageInvariant out := by rw [←eout];exact runFrom_storageInvariant _ A tape s storage _
  refine ⟨8+(fc+(6+(sc+2))),?_,?_⟩
  · have pos : 0<(width+1)^3:=by positivity
    omega
  · rw [eout]
    refine ⟨co,io,rfl,st.bits.trans fq.bits,tr.trans rMatrix,tu.trans uMatrix,?_,?_⟩
    · change factorMemoryMatrix width t.memory xbase=inverseQR b (factorMemoryMatrix width s.memory input)
      rw [tx,rMatrix,uMatrix]
      rfl
    · intro a haR haU haX haS
      exact (tmem a haX).trans (fmem a haR haU haS)

theorem inverse_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (steps : ℕ)
    (hfinish : (runFrom inverseProgram A tape s steps).status=.running) :
    ∀ i<steps,(runFrom inverseProgram A tape s i).pc≠2100:=
  runFrom_prefix_avoids_halt A tape s steps hfinish 2100 0 inverse_code_2100

end SchurFormal.InverseQRVM
