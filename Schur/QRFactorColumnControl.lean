module
public import Schur.QRFactorControl
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRApplyVM SchurFormal.QRAxpyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 65536

@[expose] def factorApplyStart (s : MachineState factorProgram) : MachineState factorProgram :=
  let a := s.naturals 59+2*s.naturals 54
  let n0 := Function.update s.naturals 32 (s.naturals 48)
  let n1 := Function.update n0 33 (s.naturals 57)
  let n2 := Function.update n1 0 (2*s.naturals 54)
  let n3 := Function.update n2 34 a
  let n4 := Function.update n3 35 (s.naturals 58)
  {s with pc:=650,naturals:=n4}

theorem factor_apply_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (width j : ℕ)
    (hpc : s.pc=600) (hs : s.status=.running)
    (hm : s.naturals 48=width) (hj : s.naturals 54=j)
    (hlt : j<width) (hz : s.naturals 60=0) (h2 : s.naturals 62=2) :
    runFrom factorProgram A tape s 6=factorApplyStart s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hm,hj,hlt,hz,h2,
    factor_code_600,factor_code_601,factor_code_602,factor_code_603,
    factor_code_604,factor_code_605,factorApplyStart,naturalOperation,Nat.mul_comm]

theorem factor_apply_start_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorApplyStart s) b width input rbase ubase scratch := by
  constructor <;> simp [factorApplyStart,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

@[expose] def factorApplyFinish (s : MachineState factorProgram) : MachineState factorProgram :=
  {s with pc:=600,naturals:=Function.update s.naturals 54 (s.naturals 54+1)}

theorem factor_apply_finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (hpc : s.pc=1050) (hs : s.status=.running)
    (h1 : s.naturals 61=1) :
    runFrom factorProgram A tape s 2=factorApplyFinish s := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,h1,factor_code_1050,factor_code_1051,
    factorApplyFinish,naturalOperation]

theorem factor_apply_finish_context (s : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ)
    (h : FactorContext s b width input rbase ubase scratch) :
    FactorContext (factorApplyFinish s) b width input rbase ubase scratch := by
  constructor <;> simp [factorApplyFinish,h.status,h.precision,h.order,h.inputBase,h.rBase,
    h.uBase,h.scratchBase,h.xBase,h.wBase,h.workBase,h.zero,h.one,h.two,h.flag]

structure FactorColumnReady (s : MachineState factorProgram)
    (b width input rbase ubase scratch base j : ℕ) : Prop where
  context : FactorContext s b width input rbase ubase scratch
  storage : StorageInvariant s
  pc : s.pc=600
  column : s.naturals 54=j
  matrixBase : s.naturals 59=base

theorem factor_column_body {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch base j : ℕ)
    (hb : 2≤b) (hj : j<width)
    (h : FactorColumnReady s b width input rbase ubase scratch base j)
    (hlayout : ApplyLayout width (factorWBase width scratch) (base+2*j)
      (factorApplyWork width scratch)) :
    let q := runFrom factorProgram A tape s (104*width+86)
    FactorColumnReady q b width input rbase ubase scratch base (j+1) ∧
      q.usedBits=s.usedBits ∧
      axpyBufferVector width q.memory (base+2*j) (2*width)=
        qrRoundedReflectorApply b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
          (axpyBufferVector width s.memory (base+2*j) (2*width)) ∧
      ApplyMemoryFrame width (base+2*j) (factorApplyWork width scratch) s.memory q.memory ∧
      ∀ r : Fin 64,48≤r.val → r≠54 → q.naturals r=s.naturals r := by
  let p := factorApplyStart s
  have cp := factor_apply_start_context s b width input rbase ubase scratch h.context
  have p32 : p.naturals 32=width := by simp [p,factorApplyStart,h.context.order]
  have p33 : p.naturals 33=factorWBase width scratch := by simp [p,factorApplyStart,h.context.wBase]
  have p34 : p.naturals 34=base+2*j := by simp [p,factorApplyStart,h.matrixBase,h.column]
  have p35 : p.naturals 35=factorApplyWork width scratch := by simp [p,factorApplyStart,h.context.workBase]
  have ip : StorageInvariant p := by
    have he := factor_apply_start_steps A tape s width j h.pc h.context.status
      h.context.order h.column hj h.context.zero h.context.two
    change StorageInvariant (factorApplyStart s)
    rw [← he]
    exact runFrom_storageInvariant factorProgram A tape s h.storage 6
  let q := runFrom factorProgram A tape p (104*width+78)
  have hq := factor_apply_call A tape p b width (factorWBase width scratch) (base+2*j)
    (factorApplyWork width scratch) hb rfl cp.status cp.precision p32 p33 p34 p35 hlayout ip
  have cq := factor_context_call p q b width input rbase ubase scratch cp hq.1
  let out := factorApplyFinish q
  have co := factor_apply_finish_context q b width input rbase ubase scratch cq
  have exec : runFrom factorProgram A tape s (104*width+86)=out := by
    rw [show 104*width+86=6+((104*width+78)+2) by omega,Operational.runFrom_add,
      factor_apply_start_steps A tape s width j h.pc h.context.status
        h.context.order h.column hj h.context.zero h.context.two,Operational.runFrom_add]
    exact factor_apply_finish_steps A tape q hq.2.1 cq.status cq.one
  have col : out.naturals 54=j+1 := by
    change q.naturals 54+1=j+1
    rw [hq.1.naturals 54 (by decide)]
    simp [p,factorApplyStart,h.column]
  have mb : out.naturals 59=base := by
    change q.naturals 59=base
    rw [hq.1.naturals 59 (by decide)]
    simp [p,factorApplyStart,h.matrixBase]
  have io : StorageInvariant out := by
    rw [← exec]
    exact runFrom_storageInvariant factorProgram A tape s h.storage _
  have nf (r : Fin 64) (hr : 48≤r.val) (hne : r≠54) : out.naturals r=s.naturals r := by
    change (Function.update q.naturals 54 (q.naturals 54+1)) r=s.naturals r
    rw [Function.update_of_ne hne,hq.1.naturals r hr]
    simp only [p,factorApplyStart,Function.update_apply]
    split_ifs <;> simp_all only [Fin.ext_iff] <;> omega
  rw [exec]
  exact ⟨⟨co,io,rfl,col,mb⟩,hq.1.usedBits,hq.2.2.1,hq.2.2.2,nf⟩

end SchurFormal.QRFactorVM
