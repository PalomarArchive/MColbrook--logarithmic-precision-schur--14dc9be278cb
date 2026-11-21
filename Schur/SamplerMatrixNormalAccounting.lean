module
public import Schur.SamplerMatrixAllPathsFrame
public section
namespace SchurFormal.SamplerMatrixVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem matrix_loop_normal_accounting {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (fuel:ℕ)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i)
    (hfuel:i+fuel=count) (hell1:1≤ell) (hem:ell≤width) (hb:2≤b)
    (hwb:width≤b) (hJpos:1≤J) (hcap:start+2*width*count≤cap)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60):
    ∃steps≤512*fuel*(width+J+1)+2,
      let out:=runFrom matrixProgram A tape s steps
      out.pc=449 ∧ out.status=.running ∧
        (out.naturals 15=0 → out.usedBits=start+2*width*count ∧ out.naturals 8=used+count):=by
  induction fuel generalizing s i with
  | zero=>
    have hi:count ≤ i:=by omega
    have hieq:i=count:=by omega
    refine ⟨2,by simp,?_⟩
    rw [complete_steps A tape s h.pc h.status (by rw [h.size,h.index];exact hi) h.zero]
    refine ⟨rfl,h.status,?_⟩
    intro _
    simp [completed,h.bits,hieq,h.reservation]
  | succ fuel ih=>
    have hi:i<count:=by omega
    obtain ⟨steps,hsteps,_,_,_,hout⟩:=matrix_iteration_return A tape s
      start b width J ell count base used entryCap i h hi hell1 hem hb hwb hJpos hcap hscaled
    rcases hout with good|bad
    · obtain ⟨more,hmore,pc,status,account⟩:=ih (runFrom matrixProgram A tape s steps) (i+1)
        good.1 (by omega)
      refine ⟨steps+more,by nlinarith,?_⟩
      rw [runFrom_add]
      exact ⟨pc,status,account⟩
    · obtain ⟨pc,status,_,flag,_⟩:=bad
      refine ⟨steps,by nlinarith,pc,status,?_⟩
      intro normal
      omega

theorem matrix_entry_normal_accounting {n cap:ℕ}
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
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60):
    ∃steps≤512*count*(width+J+1)+10,
      let out:=runFrom matrixProgram A tape s steps
      out.pc=449 ∧ out.status=.running ∧
        (out.naturals 15=0 → out.usedBits=start+2*width*count ∧ out.naturals 8=used+count):=by
  have hinit:=initialize_steps A tape s hpc hs
  let u:=initialized s
  have hures:u.naturals 16=used+count:=by simp [u,initialized,hu,hc]
  have hue:u.naturals 9=entryCap:=by simp [u,initialized,hE]
  by_cases hfit:used+count≤entryCap
  · have hguard:=guard_accepted_steps A tape u rfl hs (by rw [hures,hue];exact hfit)
    let v:MachineState matrixProgram:={u with pc:=7}
    have hv:=matrix_initialized_ready s start b width J ell count base used entryCap
      hs hp hw hJ hell hc hbase hu hE hbits h2 hpi
    obtain ⟨steps,hsteps,pc,status,account⟩:=matrix_loop_normal_accounting A tape count v
      start b width J ell count base used entryCap 0 hv (by omega) hell1 hem hb hwb hJpos hcap hscaled
    refine ⟨6+(2+steps),by nlinarith,?_⟩
    rw [runFrom_add,hinit,runFrom_add,hguard]
    exact ⟨pc,status,account⟩
  · have hguard:=guard_rejected_steps A tape u rfl hs (by rw [hue,hures];omega)
    refine ⟨8,by nlinarith,?_⟩
    rw [show 8=6+2 by decide,runFrom_add,hinit,hguard]
    refine ⟨rfl,hs,?_⟩
    intro normal
    simp [rejected] at normal

theorem matrix_chosen_return_normal_accounting {n cap:ℕ}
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
    (hStatus:(runFrom matrixProgram A tape s steps).status=.running)
    (hNormal:(runFrom matrixProgram A tape s steps).naturals 15=0):
    (runFrom matrixProgram A tape s steps).usedBits=start+2*width*count ∧
      (runFrom matrixProgram A tape s steps).naturals 8=used+count:=by
  obtain ⟨chosen,_,pc,status,account⟩:=matrix_entry_normal_accounting A tape s
    start b width J ell count base used entryCap hell1 hem hb hwb hJpos hpc hs hp hw hJ hell hc hbase
    hu hE hbits hcap h2 hpi hscaled
  have eq:=active_return_time_unique A tape s 449 0 matrix_program_return chosen steps pc status hReturn hStatus
  subst chosen
  exact account hNormal

end SchurFormal.SamplerMatrixVM
