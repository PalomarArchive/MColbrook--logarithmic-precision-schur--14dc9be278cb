module
public import Schur.InverseQRKernel
public section
namespace SchurFormal.InverseQRVM
open SchurFormal.Operational SchurFormal.QRFactorVM SchurFormal.InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem inverse_solve_all_paths_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (b width rbase ubase xbase : ℕ)
    (hpc : s.pc=1700) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 32=width) (hr : s.naturals 33=rbase)
    (hu : s.naturals 34=ubase) (hx : s.naturals 35=xbase) :
    ∃ steps≤128*(width+1)^3,
      let out:=runFrom inverseProgram A tape s steps
      InverseCallFrame s out ∧ out.pc=2000 ∧ (out.naturals 47=0 ∨ out.naturals 47=1) := by
  let e:=inverseSolveEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag⟩:=solve_entry_all_paths A tape src b width rbase ubase xbase
    rfl hs hp hw hr hu hx
  have frame:=inverse_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    300 0 (solve_control_code 300 (by unfold SolveControl;omega)) (fun _ h=>h) A tape s steps hpc
    ⟨pc,status,precision.trans hp.symm,bits⟩
  refine ⟨steps,hsteps.trans (solve_steps_bound width),frame.1,frame.2.1,?_⟩
  have h47 : (runFrom inverseProgram A tape s steps).naturals 47=
      (runFrom solveProgram A tape src steps).naturals 47:=frame.2.2.2 47
  rw [h47]
  exact flag

theorem inverse_entry_all_paths {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState inverseProgram) (b width input rbase ubase xbase scratch : ℕ)
    (hb : 2≤b) (hm0 : 1≤width)
    (hir : input+2*width*width≤rbase) (hru : rbase+2*width*width≤ubase)
    (hus : ubase+2*width*width+2*width≤scratch)
    (hsmall : (width : ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 64=width) (hi : s.naturals 65=input)
    (hr : s.naturals 66=rbase) (hu : s.naturals 67=ubase)
    (hx : s.naturals 68=xbase) (ht : s.naturals 69=scratch) (storage : StorageInvariant s) :
    ∃ steps≤8192*(width+1)^3,
      let out:=runFrom inverseProgram A tape s steps
      out.pc=2100 ∧ out.status=.running ∧ out.precision=some b ∧
        out.usedBits=s.usedBits ∧ (out.naturals 79=0 ∨ out.naturals 79=1) := by
  let p:=inverseInitialize s
  have ep : runFrom inverseProgram A tape s 8=p:=inverse_initialize_steps A tape s hpc hs
  have cp:=inverse_initialize_context s b width input rbase ubase xbase scratch hs hp hw hi hr hu hx ht
  obtain ⟨fc,hfc,fq,fpc,ff,_⟩:=inverse_factor_call A tape p b width input rbase ubase scratch hb hm0 hir hru hus hsmall
    rfl cp.status cp.precision (by simp [p,inverseInitialize,hw]) (by simp [p,inverseInitialize,hi])
    (by simp [p,inverseInitialize,hr]) (by simp [p,inverseInitialize,hu]) (by simp [p,inverseInitialize,ht]) storage
  let q:=runFrom inverseProgram A tape p fc
  have cq : InverseContext q b width input rbase ubase xbase scratch:=inverse_call_context p q b width input rbase ubase xbase scratch cp fq
  let r:=inverseSolveStart q
  have er : runFrom inverseProgram A tape q 6=r:=inverse_solve_start_steps A tape q fpc cq.status ff cq.zero cq.one
  have cr:=inverse_solve_start_context q b width input rbase ubase xbase scratch cq
  obtain ⟨sc,hsc,st,tpc,tf⟩:=inverse_solve_all_paths_call A tape r b width rbase ubase xbase
    rfl cr.status cr.precision (by simp [r,inverseSolveStart,cq.order]) (by simp [r,inverseSolveStart,cq.rBase])
    (by simp [r,inverseSolveStart,cq.uBase]) (by simp [r,inverseSolveStart,cq.xBase])
  let t:=runFrom inverseProgram A tape r sc
  have ct : InverseContext t b width input rbase ubase xbase scratch:=inverse_call_context r t b width input rbase ubase xbase scratch cr st
  have eout : runFrom inverseProgram A tape s (8+(fc+(6+(sc+2))))=inverseFinish t := by
    rw [runFrom_add,ep,runFrom_add,runFrom_add,er,runFrom_add]
    exact inverse_finish_steps A tape t tpc ct.status ct.zero
  refine ⟨8+(fc+(6+(sc+2))),?_,?_⟩
  · have pos : 0<(width+1)^3:=by positivity
    omega
  · rw [eout]
    exact ⟨rfl,ct.status,ct.precision,st.bits.trans fq.bits,tf⟩

end SchurFormal.InverseQRVM
