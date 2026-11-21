module
public import Schur.QRFactorStepControl
public import Schur.QRFactorColumnFrames
public import Schur.QRFactorReflectorMatrix
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRApplyVM SchurFormal.QRAxpyVM SchurFormal.QRTriMaskVM
open SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

@[expose] def FactorScratchOutside (width scratch a : ℕ) : Prop :=
  a<scratch ∨ applyWorkspaceEnd width (factorApplyWork width scratch)≤a

structure FactorReflectorReturn (initial current : MachineState factorProgram)
    (b width input rbase ubase scratch k : ℕ) : Prop where
  context : FactorContext current b width input rbase ubase scratch
  storage : StorageInvariant current
  pc : current.pc=190
  leading : current.naturals 53=k+1
  bits : current.usedBits=initial.usedBits
  rMatrix : factorMemoryMatrix width current.memory rbase=
    qrLowerMask (k+1)
      (factorReflectMatrix b (axpyBufferVector width initial.memory (factorWBase width scratch) 2)
        (factorMemoryMatrix width initial.memory rbase))
  uMatrix : factorMemoryMatrix width current.memory ubase=
    factorReflectMatrix b (axpyBufferVector width initial.memory (factorWBase width scratch) 2)
      (factorMemoryMatrix width initial.memory ubase)
  memory : ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
    (a<ubase ∨ ubase+2*width*width≤a) → FactorScratchOutside width scratch a →
    current.memory a=initial.memory a

theorem factor_after_unit {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width input rbase ubase scratch k : ℕ)
    (hb : 2≤b) (hm : 1≤width) (hk : k<width)
    (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hc : FactorContext s b width input rbase ubase scratch)
    (hi : StorageInvariant s) (hpc : s.pc=570) (hflag : s.naturals 23=0)
    (hlead : s.naturals 53=k) :
    FactorReflectorReturn s
      (runFrom factorProgram A tape s (218*width^2+184*width+4*k+60))
      b width input rbase ubase scratch k := by
  let ct := (104*width+86)*width
  let p := factorColumnsStart s
  have cp : FactorContext p b width input rbase ubase scratch := factorColumnsStart_context s b width input rbase ubase scratch hc
  have ep : runFrom factorProgram A tape s 5=p :=
    factor_columns_start_steps A tape s hpc hc.status hflag hc.zero hc.one
  have ip : StorageInvariant p := by rw [← ep];exact runFrom_storageInvariant _ A tape s hi 5
  have rp : FactorColumnReady p b width input rbase ubase scratch rbase 0 :=
    ⟨cp,ip,rfl,by simp [p,factorColumnsStart],by simp [p,factorColumnsStart,hc.rBase]⟩
  let q := runFrom factorProgram A tape p ct
  have hq := factor_columns_value A tape p b width input rbase ubase scratch rbase hb hm
    (by omega) rp
  have cq : FactorContext q b width input rbase ubase scratch := hq.1.ready.context
  have qchoice : q.naturals 55=0 := by
    rw [hq.1.naturals 55 (by decide) (by decide)]
    simp [p,factorColumnsStart]
  have qlead : q.naturals 53=k := by
    rw [hq.1.naturals 53 (by decide) (by decide)]
    simpa [p,factorColumnsStart] using hlead
  have qU : factorMemoryMatrix width q.memory ubase=factorMemoryMatrix width s.memory ubase := by
    exact factor_columns_preserves_matrix p q b width input rbase ubase scratch rbase width
      ubase hq.1 (Or.inr hru) (by unfold factorApplyWork;omega)
  let u := factorColumnsSwitch q
  have cu : FactorContext u b width input rbase ubase scratch := factorColumnsSwitch_context q b width input rbase ubase scratch cq
  have eu : runFrom factorProgram A tape q 5=u :=
    factor_columns_switch_steps A tape q width hq.1.ready.pc cq.status cq.order
      hq.1.ready.column qchoice cq.zero cq.one
  have iu : StorageInvariant u := by rw [← eu];exact runFrom_storageInvariant _ A tape q hq.1.ready.storage 5
  have ru : FactorColumnReady u b width input rbase ubase scratch ubase 0 :=
    ⟨cu,iu,rfl,by simp [u,factorColumnsSwitch],by simp [u,factorColumnsSwitch,cq.uBase]⟩
  let v := runFrom factorProgram A tape u ct
  have hv := factor_columns_value A tape u b width input rbase ubase scratch ubase hb hm hus ru
  have cv : FactorContext v b width input rbase ubase scratch := hv.1.ready.context
  have vchoice : v.naturals 55=1 := by
    rw [hv.1.naturals 55 (by decide) (by decide)]
    simp [u,factorColumnsSwitch]
  have vlead : v.naturals 53=k := by
    rw [hv.1.naturals 53 (by decide) (by decide)]
    simpa [u,factorColumnsSwitch] using qlead
  have vR : factorMemoryMatrix width v.memory rbase=
      factorReflectMatrix b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
        (factorMemoryMatrix width s.memory rbase) := by
    have keep := factor_columns_preserves_matrix u v b width input rbase ubase scratch ubase width
      rbase hv.1 (Or.inl hru) (by unfold factorApplyWork;omega)
    rw [keep]
    exact hq.2
  have vU : factorMemoryMatrix width v.memory ubase=
      factorReflectMatrix b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
        (factorMemoryMatrix width s.memory ubase) := by
    rw [hv.2]
    have wu : axpyBufferVector width u.memory (factorWBase width scratch) 2=
        axpyBufferVector width s.memory (factorWBase width scratch) 2 := hq.1.wVector
    have um : factorMemoryMatrix width u.memory ubase=factorMemoryMatrix width s.memory ubase := qU
    rw [wu,um]
  let v0 := factorColumnsExit v
  have cv0 : FactorContext v0 b width input rbase ubase scratch := factorColumnsExit_context v b width input rbase ubase scratch cv
  have ev0 : runFrom factorProgram A tape v 2=v0 :=
    factor_columns_exit_steps A tape v width hv.1.ready.pc cv.status cv.order
      hv.1.ready.column vchoice cv.one
  let v1 := factorMaskStart v0
  have cv1 : FactorContext v1 b width input rbase ubase scratch := factorMaskStart_context v0 b width input rbase ubase scratch cv0
  have ev1 : runFrom factorProgram A tape v0 4=v1 :=
    factor_mask_start_steps A tape v0 rfl cv0.status cv0.zero cv0.one
  have v16 : v1.naturals 16=width := by simp [v1,factorMaskStart,cv0.order]
  have v17 : v1.naturals 17=rbase := by simp [v1,factorMaskStart,cv0.rBase]
  have v18 : v1.naturals 18=factorApplyWork width scratch := by simp [v1,factorMaskStart,cv0.workBase]
  have v19 : v1.naturals 19=k+1 := by simpa [v1,factorMaskStart,v0,factorColumnsExit] using congrArg (fun j : ℕ => j+1) vlead
  let mt := 10*width^2+12*width+4*(k+1)+38
  let z := runFrom factorProgram A tape v1 mt
  have hz := factor_mask_call A tape v1 b width rbase (factorApplyWork width scratch) (k+1)
    hb (by omega) (by unfold factorApplyWork;omega) rfl cv1.status cv1.precision
    v16 v17 v18 v19
  have cz : FactorContext z b width input rbase ubase scratch := factor_context_call v1 z b width input rbase ubase scratch cv1 hz.1
  let out := factorStepFinish z
  have co : FactorContext out b width input rbase ubase scratch := factorStepFinish_context z b width input rbase ubase scratch cz
  have ez : runFrom factorProgram A tape z 2=out :=
    factor_step_finish_steps A tape z hz.2.1 cz.status cz.one
  have exec : runFrom factorProgram A tape s (218*width^2+184*width+4*k+60)=out := by
    rw [show 218*width^2+184*width+4*k+60=
      5+(ct+(5+(ct+(2+(4+(mt+2)))))) by dsimp [ct,mt];ring,
      Operational.runFrom_add,ep,Operational.runFrom_add,Operational.runFrom_add,eu,
      Operational.runFrom_add,Operational.runFrom_add,ev0,Operational.runFrom_add,ev1,
      Operational.runFrom_add]
    exact ez
  have outlead : out.naturals 53=k+1 := by
    change z.naturals 53+1=k+1
    rw [hz.1.naturals 53 (by decide)]
    simpa [v1,factorMaskStart,v0,factorColumnsExit] using congrArg (fun j : ℕ => j+1) vlead
  have zoutU : factorMemoryMatrix width z.memory ubase=factorMemoryMatrix width v.memory ubase := by
    apply factor_matrix_of_memory_eq
    intro a hlo hhi
    apply hz.2.2.2 a
    exact ⟨Or.inr (by omega),Or.inl (by unfold factorApplyWork;omega)⟩
  have outR : factorMemoryMatrix width out.memory rbase=
      qrLowerMask (k+1)
        (factorReflectMatrix b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
          (factorMemoryMatrix width s.memory rbase)) := by
    have hzM : factorMemoryMatrix width z.memory rbase=
        qrLowerMask (k+1) (factorMemoryMatrix width v1.memory rbase) := by
      ext i j
      exact hz.2.2.1 i j
    change factorMemoryMatrix width z.memory rbase=_
    rw [hzM]
    change qrLowerMask (k+1) (factorMemoryMatrix width v.memory rbase)=_
    rw [vR]
  have outU : factorMemoryMatrix width out.memory ubase=
      factorReflectMatrix b (axpyBufferVector width s.memory (factorWBase width scratch) 2)
        (factorMemoryMatrix width s.memory ubase) := zoutU.trans vU
  have mem (a : ℕ) (hr : a<rbase ∨ rbase+2*width*width≤a)
      (hu : a<ubase ∨ ubase+2*width*width≤a) (hscratch : FactorScratchOutside width scratch a) :
      out.memory a=s.memory a := by
    have ha : a<factorApplyWork width scratch ∨
        applyWorkspaceEnd width (factorApplyWork width scratch)≤a := by
      unfold FactorScratchOutside at hscratch
      unfold factorApplyWork
      rcases hscratch with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
    have marker : a<factorApplyWork width scratch ∨ factorApplyWork width scratch+width+1≤a := by
      rcases ha with h | h
      · exact Or.inl h
      · right
        unfold applyWorkspaceEnd applyOutBase applyRightBase at h
        nlinarith
    exact (hz.2.2.2 a ⟨hr,marker⟩).trans
      ((hv.1.memory a hu ha).trans (hq.1.memory a hr ha))
  have io : StorageInvariant out := by rw [← exec];exact runFrom_storageInvariant _ A tape s hi _
  rw [exec]
  exact ⟨co,io,rfl,outlead,hz.1.usedBits.trans (hv.1.bits.trans hq.1.bits),outR,outU,mem⟩

end SchurFormal.QRFactorVM
