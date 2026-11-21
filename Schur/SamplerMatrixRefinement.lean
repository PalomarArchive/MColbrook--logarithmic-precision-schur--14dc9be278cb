module
public import Schur.SamplerMatrixSamples
public import Schur.SamplerMatrixValue
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem matrix_entry_value {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell count base used entryCap:ℕ)
    (hell1:1 ≤ ell) (hem:ell ≤ width) (hb:2 ≤ b)
    (hwb:width ≤ b) (hJpos:1 ≤ J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=count) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hfit:used+count ≤ entryCap) (hcap:start+2*width*count ≤ cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (haccepted:∀q,q<count → (packetEntry tape start b width J ell q).isSome=true) :
    ∃steps,steps ≤ 512*count*(width+J+1)+10 ∧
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
  let u:=initialized s
  have hinit:=initialize_steps A tape s hpc hs
  have hures:u.naturals 16=used+count := by simp [u,initialized,hu,hc]
  have hue:u.naturals 9=entryCap := by simp [u,initialized,hE]
  have hguard:=guard_accepted_steps A tape u rfl hs (by rw [hures,hue];exact hfit)
  let v:MachineState matrixProgram:={u with pc:=7}
  have hv:=matrix_initialized_ready s start b width J ell count base used entryCap
    hs hp hw hJ hell hc hbase hu hE hbits h2 hpi
  obtain ⟨steps,hsteps,hret,hstatus,hprec,hbit,hflag,hused,hprefix,hout,h13,h22⟩:=
    matrix_loop_value A tape count v start b width J ell count base used entryCap 0
      hv (by omega) hell1 hem hb hwb hJpos hcap hscaled haccepted
      (by intro q hq;omega)
  refine ⟨6+(2+steps),by nlinarith,?_⟩
  rw [SchurFormal.Operational.runFrom_add,hinit,SchurFormal.Operational.runFrom_add,hguard]
  exact ⟨hret,hstatus,hprec,hbit,hflag,hused,hprefix,hout,h13,h22⟩

theorem sampler_matrix_some_return {n cap m r:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (start b width J ell base used entryCap:ℕ)
    (O:Matrix (Fin m) (Fin r) ℂ) (nextBit nextEntry:ℕ)
    (hvalue:samplerMatrixAt tape start used entryCap b J ell width m r=some (O,nextBit,nextEntry))
    (hell1:1 ≤ ell) (hem:ell ≤ width) (hb:2 ≤ b)
    (hwb:width ≤ b) (hJpos:1 ≤ J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hJ:s.naturals 4=J) (hell:s.naturals 5=ell)
    (hc:s.naturals 6=m*r) (hbase:s.naturals 7=base)
    (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap) (hbits:s.usedBits=start)
    (hcap:nextBit ≤ cap)
    (h2:realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi:realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2 ≤ 1/(2:ℝ)^60) :
    ∃steps,steps ≤ 512*(m*r)*(width+J+1)+10 ∧
      (runFrom matrixProgram A tape s steps).pc=449 ∧
      (runFrom matrixProgram A tape s steps).status=.running ∧
      (runFrom matrixProgram A tape s steps).precision=some b ∧
      (runFrom matrixProgram A tape s steps).usedBits=nextBit ∧
      (runFrom matrixProgram A tape s steps).naturals 15=0 ∧
      (runFrom matrixProgram A tape s steps).naturals 8=nextEntry ∧
      (∀i j,memoryComplex (runFrom matrixProgram A tape s steps).memory base r i.val j.val=O i j) ∧
      (∀address,address<base ∨ base+2*(m*r) ≤ address →
        (runFrom matrixProgram A tape s steps).memory address=s.memory address) ∧
      (runFrom matrixProgram A tape s steps).reals 13=s.reals 13 ∧
      (runFrom matrixProgram A tape s steps).reals 22=s.reals 22 := by
  obtain ⟨hfit,hnext,hnextEntry,hentries⟩:=(samplerMatrixAt_some_iff tape start used entryCap
    b J ell width m r O nextBit nextEntry).mp hvalue
  have haccepted:∀q,q<m*r → (packetEntry tape start b width J ell q).isSome=true := by
    intro q hq
    have hrpos:0<r := by
      by_contra hh
      have hz:r=0 := by omega
      simp [hz] at hq
    have hrow:q/r<m := (Nat.div_lt_iff_lt_mul hrpos).mpr hq
    have hcol:q%r<r := Nat.mod_lt q hrpos
    have hflat:q/r*r+q%r=q := by nlinarith [Nat.div_add_mod q r]
    have he:=hentries ⟨q/r,hrow⟩ ⟨q%r,hcol⟩
    change packetEntry tape start b width J ell (q/r*r+q%r)=some _ at he
    rw [hflat] at he
    simp [he]
  obtain ⟨steps,hsteps,hret,hstatus,hprec,hbit,hflag,hused,hprefix,hout,h13,h22⟩:=
    matrix_entry_value A tape s start b width J ell (m*r) base used entryCap
      hell1 hem hb hwb hJpos hpc hs hp hw hJ hell hc hbase hu hE hbits hfit
      (by rw [←hnext];exact hcap) h2 hpi hscaled haccepted
  refine ⟨steps,hsteps,hret,hstatus,hprec,hbit.trans hnext.symm,hflag,
    hused.trans hnextEntry.symm,?_,hout,h13,h22⟩
  intro i j
  have hflat:i.val*r+j.val<m*r := by
    have hi:=Nat.mul_le_mul_right r (Nat.succ_le_of_lt i.isLt)
    nlinarith [j.isLt]
  have he:=hentries i j
  change packetEntry tape start b width J ell (i.val*r+j.val)=some (O i j) at he
  have heq:=Option.some.inj ((hprefix (i.val*r+j.val) hflat).symm.trans he)
  simpa [outputEntry,memoryComplex,address,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using heq

#print axioms matrix_entry_value
#print axioms sampler_matrix_some_return
end SchurFormal.SamplerMatrixVM
