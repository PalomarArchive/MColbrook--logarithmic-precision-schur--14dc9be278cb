module
public import Schur.InverseQRControl
public section
namespace SchurFormal.InverseQRVM
open SchurFormal.Operational SchurFormal.QRFactorVM SchurFormal.InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

structure InverseCallFrame (s t : MachineState inverseProgram) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  bits : t.usedBits=s.usedBits
  naturals : ∀ r,64≤r.val → t.naturals r=s.naturals r

theorem inverse_call_transfer {P : Program}
    (e : SubroutineEmbedding P inverseProgram) (hN : P.extraNaturals+3≤64)
    (hn : ∀ i,(e.naturals i).val=i.val)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (ha : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u:=projectState e.toRegisterEmbedding 0 s
      let v:=runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision ∧ v.usedBits=u.usedBits) :
    let src:=runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst:=runFrom inverseProgram A tape s steps
    InverseCallFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧
      (∀ i,dst.naturals (e.naturals i)=src.naturals i) := by
  have hf:=kernel_subroutine_call e ret base hhalt ha A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  dsimp only at hf ⊢
  have outside (r : Fin 96) (h64 : 64≤r.val) : ∀ i,e.naturals i≠r := by
    intro i hi
    have hv:=congrArg Fin.val hi
    rw [hn] at hv
    have hi:=i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2.1,hf.2.2.2.2.1.trans hfinish.2.2.2,
    fun r hr=>hf.2.2.2.2.2.2.2.2 r (outside r hr)⟩,hf.1,hf.2.2.1,hf.2.2.2.2.2.2.1⟩

theorem inverse_call_context (s t : MachineState inverseProgram)
    (b width input rbase ubase xbase scratch : ℕ)
    (h : InverseContext s b width input rbase ubase xbase scratch) (frame : InverseCallFrame s t) :
    InverseContext t b width input rbase ubase xbase scratch :=
  ⟨frame.status,frame.precision.trans h.precision,
    (frame.naturals 64 (by decide)).trans h.order,
    (frame.naturals 65 (by decide)).trans h.inputBase,
    (frame.naturals 66 (by decide)).trans h.rBase,
    (frame.naturals 67 (by decide)).trans h.uBase,
    (frame.naturals 68 (by decide)).trans h.xBase,
    (frame.naturals 69 (by decide)).trans h.scratchBase,
    (frame.naturals 76 (by decide)).trans h.zero,
    (frame.naturals 77 (by decide)).trans h.one,
    (frame.naturals 79 (by decide)).trans h.flag⟩

theorem inverse_factor_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (b width input rbase ubase scratch : ℕ)
    (hb : 2≤b) (hm0 : 1≤width)
    (hir : input+2*width*width≤rbase) (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=100) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 48=width) (hi : s.naturals 49=input)
    (hr : s.naturals 50=rbase) (hu : s.naturals 51=ubase) (ht : s.naturals 52=scratch)
    (storage : StorageInvariant s) :
    ∃ steps≤4096*(width+1)^3,
      let out:=runFrom inverseProgram A tape s steps
      InverseCallFrame s out ∧ out.pc=1600 ∧ out.naturals 63=0 ∧
      factorMemoryMatrix width out.memory rbase=qrHouseholderR b (factorMemoryMatrix width s.memory input) ∧
      factorMemoryMatrix width out.memory ubase=(qrHouseholderStates b (factorMemoryMatrix width s.memory input) width).2 ∧
      ∀ a,(a<rbase ∨ rbase+2*width*width≤a) →
        (a<ubase ∨ ubase+2*width*width≤a) → FactorScratchOutside width scratch a →
        out.memory a=s.memory a := by
  let e:=inverseFactorEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,ret⟩:=factor_entry_return A tape src b width input rbase ubase scratch hb hm0 hir hru hus hsmall
    rfl hs hp hm hi hr hu ht (projectState_storageInvariant e.toRegisterEmbedding 0 s storage)
  have frame:=inverse_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    1500 0 factor_code_1500 (fun _ h=>h) A tape s steps hpc
    ⟨ret.pc,ret.context.status,ret.context.precision.trans hp.symm,ret.bits⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,?_,?_⟩
  · have h63 : (runFrom inverseProgram A tape s steps).naturals 63=
        (runFrom factorProgram A tape src steps).naturals 63 := frame.2.2.2 63
    exact h63.trans ret.context.flag
  · rw [frame.2.2.1]
    exact ret.rMatrix
  · rw [frame.2.2.1]
    exact ret.leftMatrix
  · intro a hr hu hs
    rw [frame.2.2.1]
    exact ret.memory a hr hu hs

theorem inverse_solve_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (b width rbase ubase xbase : ℕ)
    (hpc : s.pc=1700) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 32=width) (hr : s.naturals 33=rbase)
    (hu : s.naturals 34=ubase) (hx : s.naturals 35=xbase)
    (hR : rbase+2*width*width≤xbase) (hU : ubase+2*width*width≤xbase)
    (hdiag : ∀ i : Fin width,qrRoundedAbsSq b (MultiplyVM.memoryComplex s.memory rbase width i.val i.val)≠0) :
    ∃ steps≤128*(width+1)^3,
      let out:=runFrom inverseProgram A tape s steps
      InverseCallFrame s out ∧ out.pc=2000 ∧ out.naturals 47=0 ∧
      factorMemoryMatrix width out.memory rbase=factorMemoryMatrix width s.memory rbase ∧
      factorMemoryMatrix width out.memory ubase=factorMemoryMatrix width s.memory ubase ∧
      factorMemoryMatrix width out.memory xbase=
        inverseTriangularMatrix b width (factorMemoryMatrix width s.memory rbase) (factorMemoryMatrix width s.memory ubase) ∧
      ∀ a,a<xbase ∨ xbase+2*width*width≤a → out.memory a=s.memory a := by
  let e:=inverseSolveEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,ret⟩:=solve_entry_return A tape src b width rbase ubase xbase
    rfl hs hp hw hr hu hx hR hU hdiag
  have frame:=inverse_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    300 0 (solve_control_code 300 (by unfold SolveControl;omega)) (fun _ h=>h) A tape s steps hpc
    ⟨ret.pc,ret.context.status,ret.context.precision.trans hp.symm,ret.bits⟩
  refine ⟨steps,hsteps.trans (solve_steps_bound width),frame.1,frame.2.1,?_,?_,?_,?_,?_⟩
  · have h47 : (runFrom inverseProgram A tape s steps).naturals 47=
        (runFrom solveProgram A tape src steps).naturals 47 := frame.2.2.2 47
    exact h47.trans ret.context.flag
  · rw [frame.2.2.1]
    exact funext (fun i=>funext (ret.rValues i))
  · rw [frame.2.2.1]
    exact funext (fun i=>funext (ret.uValues i))
  · rw [frame.2.2.1]
    exact funext (fun i=>funext (ret.values i))
  · intro a ha
    rw [frame.2.2.1]
    exact ret.outside a ha

end SchurFormal.InverseQRVM
