module
public import Schur.SamplerMatrixAllPathsFrame
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem matrix_entry_total_conditional_cap {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap:ℕ)
    (hell1:1≤ell) (hem:ell≤width) (hb:2≤b) (hwb:width≤b) (hJpos:1≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:used+count≤entryCap → start+2*width*count≤cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60) :
    ∃steps,steps≤512*count*(width+J+1)+10 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (runFrom matrixProgram A tape s steps).precision=some b ∧
      (runFrom matrixProgram A tape s steps).usedBits≤start+2*width*count ∧
      (runFrom matrixProgram A tape s steps).naturals 15≤1 ∧
      (runFrom matrixProgram A tape s steps).naturals 8=
        (if (runFrom matrixProgram A tape s steps).naturals 15=0 then used+count else used) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 ∧
      ∀a,(a<base ∨ base+2*count≤a) → (runFrom matrixProgram A tape s steps).memory a=s.memory a := by
  by_cases hfit:used+count≤entryCap
  · obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,logTwo,pi⟩:=matrix_entry_total A tape s
      start b width J ell count base used entryCap hell1 hem hb hwb hJpos hpc hs hp hw hJ hell hc hbase
      hu hE hbits (hcap hfit) h2 hpi hscaled
    exact ⟨steps,hsteps,pc,status,precision,bits,flag,entries,logTwo,pi,
      matrix_chosen_return_memory_frame A tape s start b width J ell count base used entryCap steps
        hell1 hem hb hwb hJpos hpc hs hp hw hJ hell hc hbase hu hE hbits (hcap hfit) h2 hpi hscaled pc status⟩
  · have hinit:=initialize_steps A tape s hpc hs
    let u:=initialized s
    have hures:u.naturals 16=used+count:=by simp [u,initialized,hu,hc]
    have hue:u.naturals 9=entryCap:=by simp [u,initialized,hE]
    have hguard:=guard_rejected_steps A tape u rfl hs (by rw [hue,hures];omega)
    refine ⟨8,by nlinarith,?_⟩
    rw [show (8:ℕ)=6+2 by decide,runFrom_add,hinit,hguard]
    refine ⟨rfl,hs,hp,?_,by simp [rejected,initialized],?_,rfl,rfl,fun _ _=>rfl⟩
    · simp [rejected,u,initialized,hbits]
    · simp [rejected,u,initialized,hu]

theorem matrix_chosen_return_memory_frame_conditional_cap {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap:ℕ)
    (hell1:1≤ell) (hem:ell≤width) (hb:2≤b) (hwb:width≤b) (hJpos:1≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:used+count≤entryCap → start+2*width*count≤cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (steps : ℕ)
    (hReturn : (runFrom matrixProgram A tape s steps).pc=449)
    (hStatus : (runFrom matrixProgram A tape s steps).status=.running) :
    ∀a,(a<base ∨ base+2*count≤a) → (runFrom matrixProgram A tape s steps).memory a=s.memory a := by
  obtain ⟨chosen,_,pc,status,_,_,_,_,_,_,outside⟩:=matrix_entry_total_conditional_cap A tape s
    start b width J ell count base used entryCap hell1 hem hb hwb hJpos hpc hs hp
    hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled
  have heq:=active_return_time_unique A tape s 449 0 matrix_program_return chosen steps pc status hReturn hStatus
  subst chosen
  exact outside

end SchurFormal.SamplerMatrixVM
