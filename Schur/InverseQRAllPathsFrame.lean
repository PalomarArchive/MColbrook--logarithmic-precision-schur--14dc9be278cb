module
public import Schur.InverseQRAllPaths
public import Schur.InverseSolveAllPathsFrame
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.InverseQRVM
open Operational QRFactorVM InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem inverse_solve_all_paths_frame_call {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width rbase ubase xbase:ℕ)
    (hpc:s.pc=1700) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 32=width) (hr:s.naturals 33=rbase)
    (hu:s.naturals 34=ubase) (hx:s.naturals 35=xbase) :
    ∃steps,steps≤128*(width+1)^3 ∧
      InverseCallFrame s (runFrom inverseProgram A tape s steps) ∧
      (runFrom inverseProgram A tape s steps).pc=2000 ∧
      ((runFrom inverseProgram A tape s steps).naturals 47=0 ∨
        (runFrom inverseProgram A tape s steps).naturals 47=1) ∧
      ∀a,(a<xbase ∨ xbase+2*width*width≤a) →
        (runFrom inverseProgram A tape s steps).memory a=s.memory a:=by
  let e:=inverseSolveEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hSteps,pc,status,precision,bits,flag,outside⟩:=
    solve_entry_all_paths_frame A tape src b width rbase ubase xbase rfl hs hp hw hr hu hx
  have frame:=inverse_call_transfer e (by decide) (by intro i;change 0+i.val=i.val;omega)
    300 0 (solve_control_code 300 (by unfold SolveControl;omega)) (fun _ h=>h) A tape s steps hpc
      ⟨pc,status,precision.trans hp.symm,bits⟩
  refine ⟨steps,hSteps,frame.1,frame.2.1,?_,?_⟩
  · have he:(runFrom inverseProgram A tape s steps).naturals 47=
        (runFrom solveProgram A tape src steps).naturals 47:=frame.2.2.2 47
    rw [he];exact flag
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

theorem inverse_entry_all_paths_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width input rbase ubase xbase scratch:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 64=width) (hi:s.naturals 65=input)
    (hr:s.naturals 66=rbase) (hu:s.naturals 67=ubase)
    (hx:s.naturals 68=xbase) (ht:s.naturals 69=scratch) (storage:StorageInvariant s) :
    ∃steps,steps≤8192*(width+1)^3 ∧
      let out:=runFrom inverseProgram A tape s steps
      out.pc=2100 ∧ out.status=.running ∧ out.precision=some b ∧ out.usedBits=s.usedBits ∧
        (out.naturals 79=0 ∨ out.naturals 79=1) ∧
        ∀a,(a<rbase ∨ rbase+2*width*width≤a) → (a<ubase ∨ ubase+2*width*width≤a) →
          (a<xbase ∨ xbase+2*width*width≤a) → FactorScratchOutside width scratch a →
          out.memory a=s.memory a:=by
  let p:=inverseInitialize s
  have ep:=inverse_initialize_steps A tape s hpc hs
  have cp:InverseContext p b width input rbase ubase xbase scratch:=
    inverse_initialize_context s b width input rbase ubase xbase scratch hs hp hw hi hr hu hx ht
  have ip:StorageInvariant p:=by change StorageInvariant s;exact storage
  obtain ⟨fc,hfc,fq,fpc,ff,fR,fU,fOutside⟩:=inverse_factor_call A tape p b width input rbase ubase scratch
    hb hm0 hir hru hus hsmall rfl cp.status cp.precision
    (by simp [p,inverseInitialize,hw]) (by simp [p,inverseInitialize,hi])
    (by simp [p,inverseInitialize,hr]) (by simp [p,inverseInitialize,hu])
    (by simp [p,inverseInitialize,ht]) ip
  let q:=runFrom inverseProgram A tape p fc
  have cq:InverseContext q b width input rbase ubase xbase scratch:=
    inverse_call_context p q b width input rbase ubase xbase scratch cp fq
  let r:=inverseSolveStart q
  have er:=inverse_solve_start_steps A tape q fpc cq.status ff cq.zero cq.one
  have cr:InverseContext r b width input rbase ubase xbase scratch:=
    inverse_solve_start_context q b width input rbase ubase xbase scratch cq
  obtain ⟨sc,hsc,st,tpc,tf,tOutside⟩:=inverse_solve_all_paths_frame_call A tape r b width rbase ubase xbase
    rfl cr.status cr.precision (by simp [r,inverseSolveStart,cq.order])
      (by simp [r,inverseSolveStart,cq.rBase]) (by simp [r,inverseSolveStart,cq.uBase])
      (by simp [r,inverseSolveStart,cq.xBase])
  let t:=runFrom inverseProgram A tape r sc
  have ct:InverseContext t b width input rbase ubase xbase scratch:=
    inverse_call_context r t b width input rbase ubase xbase scratch cr st
  have eout:runFrom inverseProgram A tape s (8+(fc+(6+(sc+2))))=inverseFinish t:=by
    rw [runFrom_add,ep,runFrom_add,runFrom_add,er,runFrom_add]
    exact inverse_finish_steps A tape t tpc ct.status ct.zero
  refine ⟨8+(fc+(6+(sc+2))),?_,?_⟩
  · have pos:0<(width+1)^3:=by positivity
    omega
  · rw [eout]
    refine ⟨rfl,ct.status,ct.precision,st.bits.trans fq.bits,tf,?_⟩
    intro a hRa hUa hXa hSa
    exact (tOutside a hXa).trans (fOutside a hRa hUa hSa)

theorem inverse_chosen_return_memory_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState inverseProgram) (b width input rbase ubase xbase scratch steps:ℕ)
    (hb:2≤b) (hm0:1≤width)
    (hir:input+2*width*width≤rbase) (hru:rbase+2*width*width≤ubase)
    (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 64=width) (hi:s.naturals 65=input)
    (hr:s.naturals 66=rbase) (hu:s.naturals 67=ubase)
    (hx:s.naturals 68=xbase) (ht:s.naturals 69=scratch) (storage:StorageInvariant s)
    (hReturn:(runFrom inverseProgram A tape s steps).pc=2100)
    (hStatus:(runFrom inverseProgram A tape s steps).status=.running) :
    ∀a,(a<rbase ∨ rbase+2*width*width≤a) → (a<ubase ∨ ubase+2*width*width≤a) →
      (a<xbase ∨ xbase+2*width*width≤a) → FactorScratchOutside width scratch a →
      (runFrom inverseProgram A tape s steps).memory a=s.memory a:=by
  obtain ⟨chosen,hChosen,pc,status,precision,bits,flag,outside⟩:=inverse_entry_all_paths_frame A tape s
    b width input rbase ubase xbase scratch hb hm0 hir hru hus hsmall hpc hs hp hw hi hr hu hx ht storage
  have heq:=active_return_time_unique A tape s 2100 0 inverse_code_2100 chosen steps pc status hReturn hStatus
  subst chosen
  exact outside

end SchurFormal.InverseQRVM
