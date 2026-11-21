module
public import Schur.QRFactorIterations
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

theorem factor_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (width : ℕ)
    (hpc : s.pc=190) (hs : s.status=.running)
    (hm : s.naturals 48=width) (hk : s.naturals 53=width) :
    runFrom factorProgram A tape s 1={s with pc:=1500} := by
  apply factor_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hm,hk,factor_code_190]

structure FactorKernelReturn (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch : ℕ) : Prop where
  context : FactorContext current b width input rbase ubase scratch
  storage : StorageInvariant current
  pc : current.pc=1500
  bits : current.usedBits=initial.usedBits
  rMatrix : factorMemoryMatrix width current.memory rbase=
    qrHouseholderR b (factorMemoryMatrix width initial.memory input)
  leftMatrix : factorMemoryMatrix width current.memory ubase=
    (qrHouseholderStates b (factorMemoryMatrix width initial.memory input) width).2
  memory : ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
    (a<ubase ∨ ubase+2*width*width≤a) → FactorScratchOutside width scratch a →
    current.memory a=initial.memory a

theorem factor_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ)
    (hb : 2≤b) (hm0 : 1≤width)
    (hir : input+2*width*width≤rbase) (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 48=width) (hinput : s.naturals 49=input)
    (hr : s.naturals 50=rbase) (hu : s.naturals 51=ubase) (hw : s.naturals 52=scratch)
    (hi : StorageInvariant s) :
    ∃ steps≤4096*(width+1)^3,
      FactorKernelReturn s (runFrom factorProgram A tape s steps)
        b width input rbase ubase scratch := by
  let it := 28*width^2+9*width+42
  let p := runFrom factorProgram A tape s it
  have hInit := factor_initialization A tape s b width input rbase ubase scratch hb hir hru
    hpc hs hp hm hinput hr hu hw hi
  let Y := factorMemoryMatrix width s.memory input
  have hStart : FactorIterationInvariant s p b width input rbase ubase scratch Y 0 :=
    factor_iteration_initial s p b width input rbase ubase scratch hInit
  obtain ⟨loop,hlb,hLoop⟩ := factor_iterations_run A tape s p b width input rbase ubase scratch
    Y 0 width hb hm0 hru hus hsmall (by omega) hStart
  let q := runFrom factorProgram A tape p loop
  have hq : FactorIterationInvariant s q b width input rbase ubase scratch Y width := by
    simpa only [Nat.zero_add] using hLoop
  let out : MachineState factorProgram := {q with pc:=1500}
  have eReturn : runFrom factorProgram A tape q 1=out :=
    factor_return_steps A tape q width hq.pc hq.context.status hq.context.order hq.leading
  have exec : runFrom factorProgram A tape s (it+(loop+1))=out := by
    rw [Operational.runFrom_add,Operational.runFrom_add]
    exact eReturn
  have co : FactorContext out b width input rbase ubase scratch :=
    ⟨hq.context.status,hq.context.precision,hq.context.order,hq.context.inputBase,
      hq.context.rBase,hq.context.uBase,hq.context.scratchBase,hq.context.xBase,
      hq.context.wBase,hq.context.workBase,hq.context.zero,hq.context.one,hq.context.two,hq.context.flag⟩
  have io : StorageInvariant out := by rw [← exec];exact runFrom_storageInvariant _ A tape s hi _
  have bound : it+(loop+1)≤4096*(width+1)^3 := by
    dsimp [it]
    nlinarith
  refine ⟨it+(loop+1),bound,?_⟩
  rw [exec]
  exact ⟨co,io,rfl,hq.bits,hq.rMatrix,hq.uMatrix,hq.memory⟩

theorem factor_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch : ℕ)
    (hb : 2≤b) (hm0 : 1≤width)
    (hir : input+2*width*width≤rbase) (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 48=width) (hinput : s.naturals 49=input)
    (hr : s.naturals 50=rbase) (hu : s.naturals 51=ubase) (hw : s.naturals 52=scratch)
    (hi : StorageInvariant s) :
    ∃ steps≤4096*(width+1)^3,
      FactorKernelReturn s (runFrom factorProgram A tape s steps)
        b width input rbase ubase scratch ∧
      ∀ i<steps,(runFrom factorProgram A tape s i).pc≠1500 := by
  obtain ⟨steps,hbnd,h⟩ := factor_entry_return A tape s b width input rbase ubase scratch
    hb hm0 hir hru hus hsmall hpc hs hp hm hinput hr hu hw hi
  exact ⟨steps,hbnd,h,runFrom_prefix_avoids_halt A tape s steps h.context.status 1500 0 factor_code_1500⟩

end SchurFormal.QRFactorVM
