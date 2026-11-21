module
public import Schur.SamplerMatrixExecution
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.SamplerMatrixVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem matrix_loop_all_paths_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (fuel:ℕ)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i)
    (hfuel:i+fuel=count) (hell1:1≤ell) (hem:ell≤width) (hb:2≤b)
    (hwb:width≤b) (hJpos:1≤J) (hcap:start+2*width*count≤cap)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60) :
    ∃steps,steps≤512*fuel*(width+J+1)+2 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      ∀a,(a<base ∨ base+2*count≤a) → (runFrom matrixProgram A tape s steps).memory a=s.memory a:=by
  induction fuel generalizing s i with
  | zero=>
    refine ⟨2,by simp,?_⟩
    rw [complete_steps A tape s h.pc h.status (by rw [h.size,h.index];omega) h.zero]
    exact ⟨rfl,h.status,fun _ _=>rfl⟩
  | succ fuel ih=>
    have hi:i<count:=by omega
    obtain ⟨steps,hsteps,hbits,h2,hpi,hout⟩:=matrix_iteration_return A tape s
      start b width J ell count base used entryCap i h hi hell1 hem hb hwb hJpos hcap hscaled
    rcases hout with hsuccess|hfailure
    · obtain ⟨more,hmore,hpc,hs,houtside⟩:=ih (runFrom matrixProgram A tape s steps) (i+1)
        hsuccess.1 (by omega)
      refine ⟨steps+more,by nlinarith,?_⟩
      rw [runFrom_add]
      refine ⟨hpc,hs,?_⟩
      intro a ha
      exact (houtside a ha).trans (hsuccess.2.2 a (by omega) (by omega))
    · obtain ⟨hpc,hs,hp,hflag,hused,hword,hmem⟩:=hfailure
      exact ⟨steps,by nlinarith,hpc,hs,fun a _=>congrFun hmem a⟩

theorem matrix_entry_all_paths_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap:ℕ)
    (hell1:1≤ell) (hem:ell≤width) (hb:2≤b) (hwb:width≤b) (hJpos:1≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:start+2*width*count≤cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60) :
    ∃steps,steps≤512*count*(width+J+1)+10 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      ∀a,(a<base ∨ base+2*count≤a) → (runFrom matrixProgram A tape s steps).memory a=s.memory a:=by
  have hinit:=initialize_steps A tape s hpc hs
  let u:=initialized s
  have hures:u.naturals 16=used+count:=by simp [u,initialized,hu,hc]
  have hue:u.naturals 9=entryCap:=by simp [u,initialized,hE]
  by_cases hfit:used+count≤entryCap
  · have hguard:=guard_accepted_steps A tape u rfl hs (by rw [hures,hue];exact hfit)
    let v:MachineState matrixProgram:={u with pc:=7}
    have hv:=matrix_initialized_ready s start b width J ell count base used entryCap
      hs hp hw hJ hell hc hbase hu hE hbits h2 hpi
    obtain ⟨steps,hsteps,hret,hstatus,houtside⟩:=matrix_loop_all_paths_frame A tape count v
      start b width J ell count base used entryCap 0 hv (by omega) hell1 hem hb hwb hJpos hcap hscaled
    refine ⟨6+(2+steps),by nlinarith,?_⟩
    rw [runFrom_add,hinit,runFrom_add,hguard]
    exact ⟨hret,hstatus,houtside⟩
  · have hguard:=guard_rejected_steps A tape u rfl hs (by rw [hue,hures];omega)
    refine ⟨8,by nlinarith,?_⟩
    rw [show 8=6+2 by decide,runFrom_add,hinit,hguard]
    exact ⟨rfl,hs,fun _ _=>rfl⟩

theorem matrix_chosen_return_memory_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap steps:ℕ)
    (hell1:1≤ell) (hem:ell≤width) (hb:2≤b) (hwb:width≤b) (hJpos:1≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:start+2*width*count≤cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hReturn:(runFrom matrixProgram A tape s steps).pc=449)
    (hStatus:(runFrom matrixProgram A tape s steps).status=.running) :
    ∀a,(a<base ∨ base+2*count≤a) → (runFrom matrixProgram A tape s steps).memory a=s.memory a:=by
  obtain ⟨chosen,hChosen,pc,status,outside⟩:=matrix_entry_all_paths_frame A tape s
    start b width J ell count base used entryCap hell1 hem hb hwb hJpos hpc hs hp hw hJ hell hc hbase
      hu hE hbits hcap h2 hpi hscaled
  have heq:=active_return_time_unique A tape s 449 0 matrix_program_return chosen steps pc status hReturn hStatus
  subst chosen
  exact outside

end SchurFormal.SamplerMatrixVM
