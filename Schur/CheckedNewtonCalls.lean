module
public import Schur.CheckedNewtonProgram
public import Schur.MatrixMagnitudeMatrix
public import Schur.InverseQRKernel
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

structure NewtonCallFrame (s t : MachineState newtonProgram) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  bits : t.usedBits=s.usedBits
  naturals : ∀r,96 ≤ r.val → t.naturals r=s.naturals r
  reals : ∀r,32 ≤ r.val → t.reals r=s.reals r

theorem call_frame {P : Program} (e : SubroutineEmbedding P newtonProgram)
    (hLowR : ∀i,(e.reals i).val < 32) (hLowN : ∀i,(e.naturals i).val < 96)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (hactive : ∀pc,pc ≠ ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      let v := runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let src := runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst := runFrom newtonProgram A tape s steps
    NewtonCallFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀i,dst.naturals (e.naturals i)=src.naturals i) := by
  obtain ⟨hpcEnd,hs,hm,hp,hb,hR,hN,hRealFrame,hNatFrame⟩ :=
    kernel_subroutine_call e ret base hhalt hactive A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  refine ⟨⟨hs,hp.trans hfinish.2.2.1,hb.trans hfinish.2.2.2,?_,?_⟩,hpcEnd,hm,hN⟩
  · intro r hr
    apply hNatFrame r
    intro i heq
    have hv := congrArg Fin.val heq
    have hi := hLowN i
    omega
  · intro r hr
    apply hRealFrame r
    intro i heq
    have hv := congrArg Fin.val heq
    have hi := hLowR i
    omega

theorem scan_call (e : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram)
    (hactive : ∀pc,pc ≠ 12 → e.active pc)
    (hLowR : ∀i,(e.reals i).val < 32) (hLowN : ∀i,(e.naturals i).val < 96)
    {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (base : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running)
    (hc : s.naturals (e.naturals 3)=2*m*m) (hb : s.naturals (e.naturals 4)=base)
    (hlo : realValue (s.reals (e.reals 0))=-(R^100/4))
    (hhi : realValue (s.reals (e.reals 1))=R^100/4)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    ∃steps,steps ≤ 12*m*m+5 ∧
      NewtonCallFrame s (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=e.labels 12 ∧
      (runFrom newtonProgram A tape s steps).naturals (e.naturals 9)=
        (if matrixMagnitudeSafe R C then 0 else 1) ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory := by
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hm,hp,hbits,ha⟩ := MagnitudeScanVM.scan_matrix_return
    A tape u base R C rfl hs hc hb hlo hhi hmem
  have hcall := call_frame e hLowR hLowN 12 0 rfl hactive A tape s steps hpc
    ⟨hret,hstatus,hp,hbits⟩
  exact ⟨steps,hsteps,hcall.1,hcall.2.1,(hcall.2.2.2 9).trans hflag,hcall.2.2.1.trans hm⟩

theorem inverse_call {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b width input rbase ubase xbase scratch : ℕ)
    (hb : 2 ≤ b) (hm0 : 1 ≤ width)
    (hir : input+2*width*width ≤ rbase) (hru : rbase+2*width*width ≤ ubase)
    (hus : ubase+2*width*width+2*width ≤ scratch) (hux : ubase+2*width*width ≤ xbase)
    (hsmall : (width:ℝ)*roundingUnit b ≤ 1/128)
    (hdiag : ∀i:Fin width,qrRoundedAbsSq b
      (qrHouseholderR b (factorMemoryMatrix width s.memory input) i i) ≠ 0)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 64=width) (hi : s.naturals 65=input)
    (hr : s.naturals 66=rbase) (hu : s.naturals 67=ubase)
    (hx : s.naturals 68=xbase) (ht : s.naturals 69=scratch) (storage : StorageInvariant s) :
    ∃steps,steps ≤ 8192*(width+1)^3 ∧
      NewtonCallFrame s (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=2300 ∧
      (runFrom newtonProgram A tape s steps).naturals 79=0 ∧
      factorMemoryMatrix width (runFrom newtonProgram A tape s steps).memory rbase=
        qrHouseholderR b (factorMemoryMatrix width s.memory input) ∧
      factorMemoryMatrix width (runFrom newtonProgram A tape s steps).memory ubase=
        (qrHouseholderStates b (factorMemoryMatrix width s.memory input) width).2 ∧
      factorMemoryMatrix width (runFrom newtonProgram A tape s steps).memory xbase=
        inverseQR b (factorMemoryMatrix width s.memory input) ∧
      (∀a,(a < rbase ∨ rbase+2*width*width ≤ a) →
        (a < ubase ∨ ubase+2*width*width ≤ a) →
        (a < xbase ∨ xbase+2*width*width ≤ a) → FactorScratchOutside width scratch a →
        (runFrom newtonProgram A tape s steps).memory a=s.memory a) := by
  let e := inverseBlockEmbedding
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,ret⟩ := InverseQRVM.inverse_entry_return A tape u b width input rbase ubase
    xbase scratch hb hm0 hir hru hus hux hsmall hdiag rfl hs hp hw hi hr hu hx ht
    (projectState_storageInvariant e.toRegisterEmbedding 0 s storage)
  have hLowR : ∀i,(e.reals i).val < 32 := by
    intro i
    change 0+i.val < 32
    have hi := i.isLt
    change i.val < 32 at hi
    omega
  have hLowN : ∀i,(e.naturals i).val < 96 := by
    intro i
    change 0+i.val < 96
    have hi := i.isLt
    change i.val < 96 at hi
    omega
  have hcall := call_frame e hLowR hLowN 2100 0 InverseQRVM.inverse_code_2100 (fun _ h=>h)
    A tape s steps hpc ⟨ret.pc,ret.context.status,ret.context.precision.trans hp.symm,ret.bits⟩
  refine ⟨steps,hsteps,hcall.1,hcall.2.1,?_,?_,?_,?_,?_⟩
  · exact (hcall.2.2.2 79).trans ret.context.flag
  · rw [hcall.2.2.1]
    exact ret.rMatrix
  · rw [hcall.2.2.1]
    exact ret.leftMatrix
  · rw [hcall.2.2.1]
    exact ret.inverseMatrix

  · intro a haR haU haX haS
    rw [hcall.2.2.1]
    exact ret.memory a haR haU haX haS

#print axioms call_frame
#print axioms scan_call
#print axioms inverse_call
end SchurFormal.CheckedNewtonVM
