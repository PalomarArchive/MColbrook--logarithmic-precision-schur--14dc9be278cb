module
public import Schur.InitialFormationFrames
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.SamplerMatrixVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem formation_sampler_some_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState formationProgram) (start b width J ell base used entryCap nextBit nextEntry : ℕ)
    (Ghat : Matrix (Fin n) (Fin n) ℂ)
    (hvalue : samplerMatrixAt tape start used entryCap b J ell width n n=some (Ghat,nextBit,nextEntry))
    (hell1 : 1≤ell) (hem : ell≤width) (hb : 2≤b) (hwb : width≤b) (hJpos : 1≤J)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hJ : s.naturals 4=J) (hell : s.naturals 5=ell)
    (hc : s.naturals 6=n*n) (hbase : s.naturals 7=base)
    (hu : s.naturals 8=used) (hE : s.naturals 9=entryCap) (hbits : s.usedBits=start)
    (hcap : nextBit≤cap)
    (h2 : realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled : roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60) :
    ∃steps≤512*(n*n)*(width+J+1)+10,
      let out:=runFrom formationProgram A tape s steps
      FormationCallFrame s out ∧ out.pc=649 ∧ out.usedBits=nextBit ∧
      out.naturals 15=0 ∧ out.naturals 8=nextEntry ∧
      (∀i j : Fin n,memoryComplex out.memory base n i.val j.val=Ghat i j) ∧
      ∀a,a<base ∨ base+2*(n*n)≤a → out.memory a=s.memory a := by
  let e:=formationSampleEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,values,outside,_,_⟩:=
    sampler_matrix_some_return A tape src start b width J ell base used entryCap Ghat nextBit nextEntry hvalue
      hell1 hem hb hwb hJpos rfl hs hp hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    449 0 matrix_program_return (fun _ h=>h) A tape s steps hpc
    ⟨pc,status,precision.trans hp.symm⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,frame.2.2.2.1.trans bits,?_,?_,?_,?_⟩
  · have h15 : (runFrom formationProgram A tape s steps).naturals 15=
        (runFrom matrixProgram A tape src steps).naturals 15:=frame.2.2.2.2.2 15
    exact h15.trans flag
  · have h8 : (runFrom formationProgram A tape s steps).naturals 8=
        (runFrom matrixProgram A tape src steps).naturals 8:=frame.2.2.2.2.2 8
    exact h8.trans entries
  · intro i j
    rw [frame.2.2.1]
    exact values i j
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

theorem formation_sampler_all_paths_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState formationProgram) (start b width J ell count base used entryCap : ℕ)
    (hell1 : 1≤ell) (hem : ell≤width) (hb : 2≤b) (hwb : width≤b) (hJpos : 1≤J)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hJ : s.naturals 4=J) (hell : s.naturals 5=ell)
    (hc : s.naturals 6=count) (hbase : s.naturals 7=base)
    (hu : s.naturals 8=used) (hE : s.naturals 9=entryCap) (hbits : s.usedBits=start)
    (hcap : start+2*width*count≤cap)
    (h2 : realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled : roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60) :
    ∃steps≤512*count*(width+J+1)+10,
      let out:=runFrom formationProgram A tape s steps
      FormationCallFrame s out ∧ out.pc=649 ∧ out.usedBits≤start+2*width*count ∧
      out.naturals 15≤1 ∧ out.naturals 8=(if out.naturals 15=0 then used+count else used) := by
  let e:=formationSampleEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,_,_⟩:=
    matrix_entry_total A tape src start b width J ell count base used entryCap
      hell1 hem hb hwb hJpos rfl hs hp hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    449 0 matrix_program_return (fun _ h=>h) A tape s steps hpc
    ⟨pc,status,precision.trans hp.symm⟩
  have h15 : (runFrom formationProgram A tape s steps).naturals 15=
      (runFrom matrixProgram A tape src steps).naturals 15:=frame.2.2.2.2.2 15
  have h8 : (runFrom formationProgram A tape s steps).naturals 8=
      (runFrom matrixProgram A tape src steps).naturals 8:=frame.2.2.2.2.2 8
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,?_⟩
  · rw [frame.2.2.2.1]
    exact bits
  · rw [h15]
    exact flag
  · rw [h8,h15]
    exact entries

end SchurFormal.InitialFormationVM
