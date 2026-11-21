module
public import Schur.SamplerMatrixIteration
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def SamplesPrefix {cap:ℕ} (tape:FairBitTape cap)
    (start b width J ell base count:ℕ) (s:MachineState matrixProgram) : Prop :=
  ∀q,q<count → packetEntry tape start b width J ell q=some (outputEntry s base q)

theorem samplesPrefix_extend {cap:ℕ} (tape:FairBitTape cap)
    (start b width J ell base i:ℕ) (s t:MachineState matrixProgram)
    (h:SamplesPrefix tape start b width J ell base i s)
    (hentry:packetEntry tape start b width J ell i=some (outputEntry t base i))
    (hframe:∀address,address≠base+2*i → address≠base+2*i+1 → t.memory address=s.memory address) :
    SamplesPrefix tape start b width J ell base (i+1) t := by
  intro q hq
  by_cases heq:q=i
  · subst q;exact hentry
  · have hqi:q< i := by omega
    have hr:=hframe (base+2*q) (by omega) (by omega)
    have hi:=hframe (base+2*q+1) (by omega) (by omega)
    simpa only [outputEntry,hr,hi] using h q hqi

theorem matrix_loop_value {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (fuel:ℕ)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap i:ℕ)
    (h:MatrixReady s start b width J ell count base used entryCap i)
    (hfuel:i+fuel=count) (hell1:1 ≤ ell) (hem:ell ≤ width) (hb:2 ≤ b)
    (hwb:width ≤ b) (hJpos:1 ≤ J)
    (hcap:start+2*width*count ≤ cap)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (haccepted:∀q,q<count → (packetEntry tape start b width J ell q).isSome=true)
    (hprefix:SamplesPrefix tape start b width J ell base i s) :
    ∃steps,steps ≤ 512*fuel*(width+J+1)+2 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (runFrom matrixProgram A tape s steps).precision=some b ∧
      (runFrom matrixProgram A tape s steps).usedBits=start+2*width*count ∧
      (runFrom matrixProgram A tape s steps).naturals 15=0 ∧
      (runFrom matrixProgram A tape s steps).naturals 8=used+count ∧
      SamplesPrefix tape start b width J ell base count (runFrom matrixProgram A tape s steps) ∧
      (∀address,address<base ∨ base+2*count ≤ address →
        (runFrom matrixProgram A tape s steps).memory address=s.memory address) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 := by
  induction fuel generalizing s i with
  | zero=>
    have hi:count ≤ i := by omega
    have hieq:i=count := by omega
    refine ⟨2,by simp,?_⟩
    rw [complete_steps A tape s h.pc h.status (by rw [h.size,h.index];exact hi) h.zero]
    refine ⟨rfl,h.status,h.precision,?_,h.flag,?_,?_,?_,rfl,rfl⟩
    · simpa [completed,hieq] using h.bits
    · simp [completed,h.reservation]
    · simpa [SamplesPrefix,outputEntry,completed,hieq] using hprefix
    · intro address ha;rfl
  | succ fuel ih=>
    have hi:i<count := by omega
    obtain ⟨steps,hsteps,hbits,h2,hpi,hout⟩:=matrix_iteration_return A tape s
      start b width J ell count base used entryCap i h hi hell1 hem hb hwb hJpos hcap hscaled
    cases hout with
    | inl hsuccess=>
      obtain ⟨hn,hentry,hframe⟩:=hsuccess
      have hpref:=samplesPrefix_extend tape start b width J ell base i s
        (runFrom matrixProgram A tape s steps) hprefix hentry hframe
      obtain ⟨more,hmore,hpc,hs,hp,hbit,hflag,hused,hpfull,hout,h13,h22⟩:=ih
        (runFrom matrixProgram A tape s steps) (i+1) hn (by omega) hpref
      refine ⟨steps+more,by nlinarith,?_⟩
      rw [runFrom_add]
      refine ⟨hpc,hs,hp,hbit,hflag,hused,hpfull,?_,h13.trans h2,h22.trans hpi⟩
      intro address ha
      exact (hout address ha).trans (hframe address (by omega) (by omega))
    | inr hfailure=>
      have hword:=hfailure.2.2.2.2.2.1
      have hacc:=haccepted i hi
      rw [hword] at hacc
      contradiction

#print axioms samplesPrefix_extend
#print axioms matrix_loop_value
end SchurFormal.SamplerMatrixVM
