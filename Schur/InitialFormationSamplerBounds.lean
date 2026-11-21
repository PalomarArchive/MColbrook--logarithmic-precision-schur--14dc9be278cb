module
public import Schur.InitialFormationSamplerFrame
public import Schur.SamplerMatrixNaturalBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.SamplerMatrixVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem formation_sampler_all_paths_bounded_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState formationProgram) (start b width J ell count base used entryCap M : ℕ)
    (hell1 : 1≤ell) (hem : ell≤width) (hb : 2≤b) (hwb : width≤b) (hJpos : 1≤J)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hJ : s.naturals 4=J) (hell : s.naturals 5=ell)
    (hc : s.naturals 6=count) (hbase : s.naturals 7=base)
    (hu : s.naturals 8=used) (hE : s.naturals 9=entryCap) (hbits : s.usedBits=start)
    (hcap : start+2*width*count≤cap)
    (h2 : realValue (s.reals 13)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22)=samplerRoundedPi b J)
    (hscaled : roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (res : MatrixNaturalResources M width J) (hNat : ∀r,s.naturals r≤M)
    (hEnd : base+2*count≤M) (hreserve : used+count≤M) :
    ∃steps≤512*count*(width+J+1)+10,
      let result:=runFrom formationProgram A tape s steps
      FormationCallFrame s result ∧ result.pc=649 ∧ result.usedBits≤start+2*width*count ∧
      result.naturals 15≤1 ∧ result.naturals 8=(if result.naturals 15=0 then used+count else used) ∧
      (∀r,result.naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16)) := by
  let e:=formationSampleEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,entries,_,_⟩:=
    matrix_entry_total A tape src start b width J ell count base used entryCap
      hell1 hem hb hwb hJpos rfl hs hp hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled
  have frame:=formation_call_transfer e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    449 0 matrix_program_return (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision.trans hp.symm⟩
  obtain ⟨chosen,_,cpc,cs,reset,through⟩:=matrix_entry_natural_bounds A tape src
    start b width J ell count base used entryCap M hell1 hem hb hwb hJpos rfl hs hp
    hw hJ hell hc hbase hu hE hbits hcap h2 hpi hscaled res (fun r=>hNat (e.naturals r)) hEnd hreserve
  have eq:=active_return_time_unique A tape src 449 0 matrix_program_return chosen steps cpc cs pc status
  subst chosen
  have prefixBound : ∀t,t≤steps → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16):=by
    apply subroutine_prefix_naturals_bound e 449 0 matrix_program_return (fun _ h=>h) A tape s steps
      (M^(2^16)) hpc status
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact through
  have returnBound:=subroutine_return_naturals_bound e 449 0 matrix_program_return (fun _ h=>h)
    A tape s steps M hpc status hNat reset
  have h15 : (runFrom formationProgram A tape s steps).naturals 15=
      (runFrom matrixProgram A tape src steps).naturals 15:=frame.2.2.2.2.2 15
  have h8 : (runFrom formationProgram A tape s steps).naturals 8=
      (runFrom matrixProgram A tape src steps).naturals 8:=frame.2.2.2.2.2 8
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,?_,returnBound,prefixBound⟩
  · rw [frame.2.2.2.1];exact bits
  · rw [h15];exact flag
  · rw [h8,h15];exact entries

end SchurFormal.InitialFormationVM
