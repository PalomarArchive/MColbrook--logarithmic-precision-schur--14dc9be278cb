module
public import Schur.InitialFormationInputCall
public import Schur.InitialFormationControlFrames
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure FormationSamplingReady {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (initial current : MachineState formationProgram)
    (b input sample scaled out width J ell entryCap : ℕ) (gamma : ℝ) : Prop where
  context : FormationContext current b n input sample scaled out width J ell entryCap 0 gamma
  pc : current.pc=200
  bits : current.usedBits=initial.usedBits
  input : ∀i j : Fin n,memoryComplex current.memory input n i.val j.val=roundMatrix b A i j
  input3 : current.naturals 3=width
  input4 : current.naturals 4=J
  input5 : current.naturals 5=ell
  input6 : current.naturals 6=n*n
  input7 : current.naturals 7=sample
  input8 : current.naturals 8=0
  input9 : current.naturals 9=entryCap
  logTwo : realValue (current.reals 13)=samplerReducedLog b J 2
  pi : realValue (current.reals 22)=samplerRoundedPi b J

theorem formation_prepare_sampler {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b input sample scaled out width J ell entryCap : ℕ) (gamma : ℝ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 128=n) (hi : s.naturals 129=input) (hg : s.naturals 130=sample)
    (ht : s.naturals 131=scaled) (ho : s.naturals 132=out) (hw : s.naturals 133=width)
    (hJ : s.naturals 134=J) (hell : s.naturals 135=ell) (hE : s.naturals 136=entryCap)
    (hgamma : realValue (s.reals 32)=gamma)
    (h2 : realValue (s.reals 33)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 34)=samplerRoundedPi b J) :
    FormationSamplingReady A s (runFrom formationProgram A tape s (10*n*n+22))
      b input sample scaled out width J ell entryCap gamma := by
  let p:=formationInitialize s
  have cp:=formation_initialize_context s b n input sample scaled out width J ell entryCap gamma
    hs hp hn hi hg ht ho hw hJ hell hE hgamma h2 hpi
  have p3 : p.naturals 3=2*n*n:=by simp [p,formationInitialize,hn,Nat.mul_comm,Nat.mul_assoc]
  have p4 : p.naturals 4=input:=by simp [p,formationInitialize,hi]
  let q:=runFrom formationProgram A tape p (10*n*n+3)
  have hq:=formation_input_call A tape p b input rfl cp.status cp.precision p3 p4
  have cq : FormationContext q b n input sample scaled out width J ell entryCap 0 gamma:=
    formation_context_call p q b n input sample scaled out width J ell entryCap 0 gamma cp hq.1
  let r:=formationSampleStart q
  have cr : FormationContext r b n input sample scaled out width J ell entryCap 0 gamma:=
    formation_context_call q r b n input sample scaled out width J ell entryCap 0 gamma cq (formation_sample_start_frame q cq.status)
  have initialRun : runFrom formationProgram A tape s 9=p:=formation_initialize_steps A tape s hpc hs
  have finalRun : runFrom formationProgram A tape s (10*n*n+22)=r:=by
    rw [show 10*n*n+22=9+((10*n*n+3)+10) by omega,Operational.runFrom_add,initialRun,Operational.runFrom_add]
    exact formation_sample_start_steps A tape q hq.2.1 cq.status cq.zero
  rw [finalRun]
  exact ⟨cr,rfl,hq.2.2.1,hq.2.2.2.1,
    by simp [r,formationSampleStart,cq.sampleWidth],by simp [r,formationSampleStart,cq.terms],
    by simp [r,formationSampleStart,cq.cutoff],by simp [r,formationSampleStart,cq.size],
    by simp [r,formationSampleStart,cq.sampleBase],by simp [r,formationSampleStart,cq.used],
    by simp [r,formationSampleStart,cq.capacity],by simpa [r,formationSampleStart] using cq.logTwo,
    by simpa [r,formationSampleStart] using cq.pi⟩

end SchurFormal.InitialFormationVM
