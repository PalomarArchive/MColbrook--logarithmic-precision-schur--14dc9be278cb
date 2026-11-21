module
public import Schur.SamplerMatrixIteration
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem matrix_loop_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (fuel:ℕ)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i)
    (hfuel:i+fuel=count) (hell1:1 ≤ ell) (hem:ell ≤ width) (hb:2 ≤ b)
    (hwb:width ≤ b) (hJpos:1 ≤ J)
    (hcap:start+2*width*count ≤ cap)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60) :
    ∃steps,steps ≤ 512*fuel*(width+J+1)+2 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (runFrom matrixProgram A tape s steps).precision=some b ∧
      (runFrom matrixProgram A tape s steps).usedBits ≤ start+2*width*count ∧
      (runFrom matrixProgram A tape s steps).naturals 15 ≤ 1 ∧
      (runFrom matrixProgram A tape s steps).naturals 8=
        (if (runFrom matrixProgram A tape s steps).naturals 15=0 then used+count else used) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 := by
  induction fuel generalizing s i with
  | zero=>
    have hi:count ≤ i := by omega
    have hieq:i=count := by omega
    refine ⟨2,by simp,?_⟩
    rw [complete_steps A tape s h.pc h.status (by rw [h.size,h.index];exact hi) h.zero]
    refine ⟨rfl,h.status,h.precision,?_,?_,?_,rfl,rfl⟩
    · simpa [completed,h.bits,hieq]
    · simp [completed,h.flag]
    · simp [completed,h.flag,h.reservation]
  | succ fuel ih=>
    have hi:i<count := by omega
    obtain ⟨steps,hsteps,hbits,h2,hpi,hout⟩:=matrix_iteration_return A tape s
      start b width J ell count base used entryCap i h hi hell1 hem hb hwb hJpos hcap hscaled
    cases hout with
    | inl hsuccess=>
      obtain ⟨more,hmore,hpc,hs,hp,hbnd,hflag,hused,h13,h22⟩:=ih
        (runFrom matrixProgram A tape s steps) (i+1) hsuccess.1 (by omega)
      refine ⟨steps+more,by nlinarith,?_⟩
      rw [runFrom_add]
      exact ⟨hpc,hs,hp,hbnd,hflag,hused,h13.trans h2,h22.trans hpi⟩
    | inr hfailure=>
      obtain ⟨hpc,hs,hp,hflag,hused,hword,hmem⟩:=hfailure
      refine ⟨steps,by nlinarith,hpc,hs,hp,?_,by omega,?_,h2,hpi⟩
      · rw [hbits]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left (2*width) (by omega : i+1 ≤ count)) start
      · simpa only [hflag,show ¬(1:ℕ)=0 by decide,ite_false] using hused

theorem matrix_entry_total {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap:ℕ)
    (hell1:1 ≤ ell) (hem:ell ≤ width) (hb:2 ≤ b)
    (hwb:width ≤ b) (hJpos:1 ≤ J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:start+2*width*count ≤ cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60) :
    ∃steps,steps ≤ 512*count*(width+J+1)+10 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (runFrom matrixProgram A tape s steps).precision=some b ∧
      (runFrom matrixProgram A tape s steps).usedBits ≤ start+2*width*count ∧
      (runFrom matrixProgram A tape s steps).naturals 15 ≤ 1 ∧
      (runFrom matrixProgram A tape s steps).naturals 8=
        (if (runFrom matrixProgram A tape s steps).naturals 15=0 then used+count else used) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 := by
  have hinit:=initialize_steps A tape s hpc hs
  let u:=initialized s
  have hures:u.naturals 16=used+count := by simp [u,initialized,hu,hc]
  have hue:u.naturals 9=entryCap := by simp [u,initialized,hE]
  by_cases hfit:used+count ≤ entryCap
  · have hguard:=guard_accepted_steps A tape u rfl hs (by rw [hures,hue];exact hfit)
    let v:MachineState matrixProgram:={u with pc:=7}
    have hv:=matrix_initialized_ready s start b width J ell count base used entryCap
      hs hp hw hJ hell hc hbase hu hE hbits h2 hpi
    obtain ⟨steps,hsteps,hret,hstatus,hprec,hbit,hflag,hused,h13,h22⟩:=
      matrix_loop_return A tape count v start b width J ell count base used entryCap 0
        hv (by omega) hell1 hem hb hwb hJpos hcap hscaled
    refine ⟨6+(2+steps),by nlinarith,?_⟩
    rw [runFrom_add,hinit,runFrom_add,hguard]
    exact ⟨hret,hstatus,hprec,hbit,hflag,hused,h13,h22⟩
  · have hbad:entryCap<used+count := by omega
    have hguard:=guard_rejected_steps A tape u rfl hs (by rw [hue,hures];exact hbad)
    refine ⟨6+2,by nlinarith,?_⟩
    rw [runFrom_add,hinit,hguard]
    refine ⟨rfl,hs,hp,?_,by simp [rejected,initialized],?_,rfl,rfl⟩
    · simp [rejected,u,initialized,hbits]
    · simp [rejected,u,initialized,hu]

#print axioms matrix_loop_return
#print axioms matrix_entry_total
end SchurFormal.SamplerMatrixVM
