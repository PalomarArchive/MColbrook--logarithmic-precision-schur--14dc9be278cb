module
public import Schur.InitialFormationSamplingReady
public import Schur.InitialFormationSamplerCall
public import Schur.InitialFormationRootControl
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure FormationDivisionReady {n : ℕ} (A Ghat : Matrix (Fin n) (Fin n) ℂ)
    (initial current : MachineState formationProgram)
    (b input sample scaled out width J ell entryCap nextBit : ℕ) (gamma : ℝ) : Prop where
  context : FormationContext current b n input sample scaled out width J ell entryCap (n*n) gamma
  pc : current.pc=700
  bits : current.usedBits=nextBit
  input : ∀i j : Fin n,memoryComplex current.memory input n i.val j.val=roundMatrix b A i j
  gaussian : ∀i j : Fin n,memoryComplex current.memory sample n i.val j.val=Ghat i j
  input3 : current.naturals 3=2*n*n
  input4 : current.naturals 4=sample
  input5 : current.naturals 5=0
  input6 : current.naturals 6=scaled
  coefficient : realValue (current.reals 1)=formationRoot b n

theorem formation_sample_value {n cap : ℕ}
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (initial s : MachineState formationProgram) (b input sample scaled out width J ell entryCap nextBit : ℕ) (gamma : ℝ)
    (ready : FormationSamplingReady A initial s b input sample scaled out width J ell entryCap gamma)
    (hvalue : samplerMatrixAt tape initial.usedBits 0 entryCap b J ell width n n=some (Ghat,nextBit,n*n))
    (hell1 : 1≤ell) (hem : ell≤width) (hb : 2≤b) (hwb : width≤b) (hJpos : 1≤J)
    (hcap : nextBit≤cap) (hscaled : roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hn : 1≤n) (hOrder : (n:ℝ)^2*roundingUnit b≤1/4)
    (hsep : input+2*n*n≤sample) :
    ∃steps≤512*(n*n)*(width+J+1)+22,
      FormationDivisionReady A Ghat initial (runFrom formationProgram A tape s steps)
        b input sample scaled out width J ell entryCap nextBit gamma := by
  obtain ⟨count,hcount,fq,pc,bits,flag,used,values,outside⟩:=formation_sampler_some_call A tape s
    initial.usedBits b width J ell sample 0 entryCap nextBit (n*n) Ghat hvalue
    hell1 hem hb hwb hJpos ready.pc ready.context.status ready.context.precision
    ready.input3 ready.input4 ready.input5 ready.input6 ready.input7 ready.input8 ready.input9
    ready.bits hcap ready.logTwo ready.pi hscaled
  let q:=runFrom formationProgram A tape s count
  have cq : FormationContext q b n input sample scaled out width J ell entryCap 0 gamma:=
    formation_context_call s q b n input sample scaled out width J ell entryCap 0 gamma ready.context fq
  let r:=formationDivideStart q b
  have hcast:=formationOrder_exact b hb n hn hOrder
  have actualCast : realValue (roundBits b (q.naturals 128:ℝ))=(q.naturals 128:ℝ):=by
    rw [cq.order]
    exact hcast
  have positive : 0<formationRoot b n:=(formationRoot_bounds b hb n hn).2.1
  have actualRoot : realValue (formationRootFloat b (q.naturals 128))≠0:=by
    rw [cq.order,formation_root_float_value b n hcast]
    exact positive.ne'
  have er : runFrom formationProgram A tape q 12=r:=formation_divide_start_steps A tape q b
    pc cq.status cq.precision flag cq.zero cq.one actualCast actualRoot
  have returnedEntry : q.naturals 8=n*n:=used
  have cr : FormationContext r b n input sample scaled out width J ell entryCap (n*n) gamma:=by
    simpa only [r,returnedEntry] using formation_divide_start_context q b n input sample scaled out width J ell entryCap 0 gamma cq
  have inputValues : ∀i j : Fin n,memoryComplex r.memory input n i.val j.val=roundMatrix b A i j:=by
    intro i j
    exact (formation_memory_matrix_preserved s.memory q.memory input sample (2*(n*n)) outside (Or.inl hsep) i j).trans (ready.input i j)
  refine ⟨count+12,by omega,?_⟩
  rw [Operational.runFrom_add,er]
  exact ⟨cr,rfl,bits,inputValues,values,
    by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,cq.components],
    by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,cq.sampleBase],
    by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted],
    by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,cq.scaledBase],
    formation_divide_start_root q b n cq.order hcast⟩

end SchurFormal.InitialFormationVM
