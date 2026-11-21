module
public import Schur.InitialFormationSetup
public import Schur.FormationScalar
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

@[expose] noncomputable def formationRootFloat (b n : ℕ) : BinaryFloat:=
  roundBits b (Real.sqrt (realValue (roundBits b (n : ℝ))))

theorem formation_root_float_value (b n : ℕ) (hcast : realValue (roundBits b (n : ℝ))=(n : ℝ)) :
    realValue (formationRootFloat b n)=formationRoot b n := by
  simp only [formationRootFloat,hcast,formationRoot,qrRoundReal]

@[expose] def formationCounted (s : MachineState formationProgram) : MachineState formationProgram:=
  {s with pc:=652,naturals:=Function.update s.naturals 137 (s.naturals 8)}

theorem formation_counted_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram)
    (hpc : s.pc=649) (hs : s.status=.running)
    (hf : s.naturals 15=0) (hz : s.naturals 140=0) (h1 : s.naturals 141=1) :
    runFrom formationProgram A tape s 3=formationCounted s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hf,hz,h1,formationCounted,naturalOperation,
    formation_sample_return_code,formation_code_650,formation_code_651]

@[expose] noncomputable def formationRootLoaded (s : MachineState formationProgram) (b : ℕ) :
    MachineState formationProgram:=
  let r0:=Function.update s.reals 35 (formationRootFloat b (s.naturals 128))
  let r1:=Function.update r0 0 (roundBits b 0)
  {s with pc:=655,reals:=r1}

theorem formation_root_loaded_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b : ℕ)
    (hpc : s.pc=652) (hs : s.status=.running) (hp : s.precision=some b)
    (hcast : 0≤realValue (roundBits b (s.naturals 128 : ℝ))) :
    runFrom formationProgram A tape s 3=formationRootLoaded s b := by
  have hneg : ¬realValue (roundBits b (s.naturals 128 : ℝ))<0:=not_lt.mpr hcast
  have literal : (formationProgram.constants 0 : ℝ)=0:=by change ((0:ℚ):ℝ)=0;norm_num
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,hneg,literal,formationRootLoaded,formationRootFloat,
    formation_code_652,formation_code_653,formation_code_654]

@[expose] def formationCoefficientReady (s : MachineState formationProgram) : MachineState formationProgram:=
  let n0:=Function.update s.naturals 3 (s.naturals 139)
  let n1:=Function.update n0 4 (s.naturals 130)
  let n2:=Function.update n1 5 0
  let n3:=Function.update n2 6 (s.naturals 131)
  {s with pc:=700,naturals:=n3,reals:=Function.update s.reals 1 (s.reals 35)}

theorem formation_coefficient_ready_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (hpc : s.pc=655) (hs : s.status=.running)
    (hne : realValue (s.reals 35)≠realValue (s.reals 0)) (hz : s.naturals 140=0) :
    runFrom formationProgram A tape s 6=formationCoefficientReady s := by
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hne,hz,formationCoefficientReady,naturalOperation,
    formation_code_655,formation_code_656,formation_code_657,formation_code_658,formation_code_659,formation_code_660]

@[expose] noncomputable def formationDivideStart (s : MachineState formationProgram) (b : ℕ) :
    MachineState formationProgram:=
  formationCoefficientReady (formationRootLoaded (formationCounted s) b)

theorem formation_divide_start_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b : ℕ)
    (hpc : s.pc=649) (hs : s.status=.running) (hp : s.precision=some b)
    (hf : s.naturals 15=0) (hz : s.naturals 140=0) (h1 : s.naturals 141=1)
    (hcast : realValue (roundBits b (s.naturals 128 : ℝ))=(s.naturals 128 : ℝ))
    (hroot : realValue (formationRootFloat b (s.naturals 128))≠0) :
    runFrom formationProgram A tape s 12=formationDivideStart s b := by
  let p:=formationCounted s
  let q:=formationRootLoaded p b
  have ep : runFrom formationProgram A tape s 3=p:=formation_counted_steps A tape s hpc hs hf hz h1
  have nonneg : 0≤realValue (roundBits b (p.naturals 128 : ℝ)):=by
    have actual : p.naturals 128=s.naturals 128:=by simp [p,formationCounted]
    rw [actual,hcast]
    positivity
  have eq : runFrom formationProgram A tape p 3=q:=formation_root_loaded_steps A tape p b rfl hs hp nonneg
  have hne : realValue (q.reals 35)≠realValue (q.reals 0):=by
    have zero : realValue (roundBits b 0)=0:=by simp [roundBits,realValue,floatZero]
    simpa only [q,p,formationRootLoaded,formationCounted,Function.update_apply,Fin.reduceEq,ite_true,ite_false,zero] using hroot
  rw [show (12:ℕ)=3+(3+6) by decide,runFrom_add,ep,runFrom_add,eq]
  exact formation_coefficient_ready_steps A tape q rfl hs hne (by simpa [q,p,formationRootLoaded,formationCounted] using hz)

@[expose] def formationSampleRejected (s : MachineState formationProgram) : MachineState formationProgram:=
  {s with
    pc:=900
    naturals:=Function.update (Function.update s.naturals 137 (s.naturals 8)) 143 1}

theorem formation_sample_reject_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram)
    (hpc : s.pc=649) (hs : s.status=.running) (hf : s.naturals 15≠0)
    (hz : s.naturals 140=0) (h1 : s.naturals 141=1) :
    runFrom formationProgram A tape s 4=formationSampleRejected s := by
  have failed : ¬s.naturals 15<1:=by omega
  apply formation_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hz,h1,failed,formationSampleRejected,naturalOperation,
    formation_sample_return_code,formation_code_650,formation_code_651,formation_code_880]

theorem formation_divide_start_context (s : MachineState formationProgram)
    (b n input sample scaled out width J ell entryCap used : ℕ) (gamma : ℝ)
    (h : FormationContext s b n input sample scaled out width J ell entryCap used gamma) :
    FormationContext (formationDivideStart s b) b n input sample scaled out width J ell entryCap (s.naturals 8) gamma := by
  constructor <;>simp [formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,
    h.status,h.precision,h.order,h.inputBase,h.sampleBase,h.scaledBase,
    h.outputBase,h.sampleWidth,h.terms,h.cutoff,h.capacity,h.size,h.components,h.zero,h.one,h.two,h.flag,h.gamma,h.logTwo,h.pi]

theorem formation_divide_start_root (s : MachineState formationProgram) (b n : ℕ)
    (hn : s.naturals 128=n) (hcast : realValue (roundBits b (n : ℝ))=(n : ℝ)) :
    realValue ((formationDivideStart s b).reals 1)=formationRoot b n := by
  simpa [formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,hn] using
    formation_root_float_value b n hcast

end SchurFormal.InitialFormationVM
