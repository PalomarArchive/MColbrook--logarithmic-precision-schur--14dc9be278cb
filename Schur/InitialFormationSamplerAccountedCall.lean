module
public import Schur.InitialFormationSamplerCall
public import Schur.SamplerMatrixAllPathsFrame
public import Schur.SamplerMatrixNormalAccounting
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.SamplerMatrixVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem formation_sampler_all_paths_accounted_call {n cap : ℕ}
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
      out.naturals 15≤1 ∧ out.naturals 8=(if out.naturals 15=0 then used+count else used) ∧
      (∀a,a < base ∨ base+2*count ≤ a → out.memory a=s.memory a) ∧
      (out.naturals 15=0 → out.usedBits=start+2*width*count) := by
  let e:=formationSampleEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,_,_⟩:=
    matrix_entry_total A tape src start b width J ell count base used entryCap
      hell1 hem hb hwb hJpos rfl hs hp hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    449 0 matrix_program_return (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision.trans hp.symm⟩
  have h15 : (runFrom formationProgram A tape s steps).naturals 15=
      (runFrom matrixProgram A tape src steps).naturals 15:=frame.2.2.2.2.2 15
  have h8 : (runFrom formationProgram A tape s steps).naturals 8=
      (runFrom matrixProgram A tape src steps).naturals 8:=frame.2.2.2.2.2 8
  have outside:=matrix_chosen_return_memory_frame A tape src start b width J ell count base used entryCap steps
    hell1 hem hb hwb hJpos rfl hs hp hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled pc status
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,?_,?_,?_⟩
  · rw [frame.2.2.2.1];exact bits
  · rw [h15];exact flag
  · rw [h8,h15];exact entries
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

  · intro normal
    have account:=matrix_chosen_return_normal_accounting A tape src start b width J ell count base used entryCap steps
      hell1 hem hb hwb hJpos rfl hs hp hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled pc status
      (h15.symm.trans normal)
    exact frame.2.2.2.1.trans account.1

end SchurFormal.InitialFormationVM
