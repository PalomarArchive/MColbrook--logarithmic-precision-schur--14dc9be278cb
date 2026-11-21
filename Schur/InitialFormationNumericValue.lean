module
public import Schur.InitialFormationSampleValue
public import Schur.InitialFormationArithmeticCalls
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure FormationValueReturn {n : ℕ} (A Ghat : Matrix (Fin n) (Fin n) ℂ)
    (current : MachineState formationProgram)
    (b input sample scaled out width J ell entryCap nextBit : ℕ) (gamma : ℝ) : Prop where
  context : FormationContext current b n input sample scaled out width J ell entryCap (n*n) gamma
  pc : current.pc=900
  bits : current.usedBits=nextBit
  value : ∀i j : Fin n,memoryComplex current.memory out n i.val j.val=formationInput b gamma A Ghat i j

theorem formation_numeric_value {n cap : ℕ}
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (initial s : MachineState formationProgram) (b input sample scaled out width J ell entryCap nextBit : ℕ) (gamma : ℝ)
    (ready : FormationDivisionReady A Ghat initial s b input sample scaled out width J ell entryCap nextBit gamma)
    (hb : 2≤b) (hn : 1≤n)
    (hinput : input+2*n*n≤scaled) (hscaled : scaled+2*n*n≤sample)
    (hout : out≤scaled) (hleft : out ≤ input ∨ input+2*n*n≤out) :
    ∃steps≤60*n*n+32,
      FormationValueReturn A Ghat (runFrom formationProgram A tape s steps)
        b input sample scaled out width J ell entryCap nextBit gamma := by
  have denominator : formationRoot b n≠0:=(formationRoot_bounds b hb n hn).2.1.ne'
  obtain ⟨dc,hdc,df,dpc,dbits,dflag,dvalues,doutside⟩:=formation_divide_call A tape s b sample 0 scaled
    (formationRoot b n) Ghat ready.pc ready.context.status ready.context.precision
    ready.input3 ready.input4 ready.input5 ready.input6 (Or.inl (by omega)) ready.coefficient denominator ready.gaussian
  let d:=runFrom formationProgram A tape s dc
  have cd : FormationContext d b n input sample scaled out width J ell entryCap (n*n) gamma:=
    formation_context_call s d b n input sample scaled out width J ell entryCap (n*n) gamma ready.context df
  have divided : ∀i j : Fin n,memoryComplex d.memory scaled n i.val j.val=formationDivide b Ghat i j:=dvalues
  have inputD : ∀i j : Fin n,memoryComplex d.memory input n i.val j.val=roundMatrix b A i j:=by
    intro i j
    exact (formation_memory_matrix_preserved s.memory d.memory input scaled (2*n*n) doutside (Or.inl hinput) i j).trans (ready.input i j)
  let p:=formationScaleStart d
  have ep : runFrom formationProgram A tape d 7=p:=formation_scale_start_steps A tape d dpc cd.status dflag cd.zero cd.one
  have cp : FormationContext p b n input sample scaled out width J ell entryCap (n*n) gamma:=
    formation_context_call d p b n input sample scaled out width J ell entryCap (n*n) gamma cd (formation_scale_start_frame d cd.status)
  obtain ⟨mc,hmc,mf,mpc,mbits,mflag,mvalues,moutside⟩:=formation_scale_call A tape p b scaled 0 scaled gamma
    (formationDivide b Ghat) rfl cp.status cp.precision
    (by simp [p,formationScaleStart,cd.components]) (by simp [p,formationScaleStart,cd.scaledBase])
    (by simp [p,formationScaleStart]) (by simp [p,formationScaleStart,cd.scaledBase])
    (Or.inl (by omega)) (by simpa [p,formationScaleStart] using cd.gamma) divided
  let m:=runFrom formationProgram A tape p mc
  have cm : FormationContext m b n input sample scaled out width J ell entryCap (n*n) gamma:=
    formation_context_call p m b n input sample scaled out width J ell entryCap (n*n) gamma cp mf
  have scaledValues : ∀i j : Fin n,memoryComplex m.memory scaled n i.val j.val=formationScale b gamma Ghat i j:=mvalues
  have inputM : ∀i j : Fin n,memoryComplex m.memory input n i.val j.val=roundMatrix b A i j:=by
    intro i j
    exact (formation_memory_matrix_preserved p.memory m.memory input scaled (2*n*n) moutside (Or.inl hinput) i j).trans (inputD i j)
  let q:=formationAddStart m
  have eq : runFrom formationProgram A tape m 5=q:=formation_add_start_steps A tape m mpc cm.status cm.zero
  have cq : FormationContext q b n input sample scaled out width J ell entryCap (n*n) gamma:=
    formation_context_call m q b n input sample scaled out width J ell entryCap (n*n) gamma cm (formation_add_start_frame m cm.status)
  obtain ⟨ac,hac,af,apc,abits,aflag,avalues,_⟩:=formation_add_call A tape q b input scaled out
    (roundMatrix b A) (formationScale b gamma Ghat) rfl cq.status cq.precision
    (by simp [q,formationAddStart,cm.components]) (by simp [q,formationAddStart,cm.inputBase])
    (by simp [q,formationAddStart,cm.scaledBase]) (by simp [q,formationAddStart,cm.outputBase])
    hleft (Or.inl hout) inputM scaledValues
  let a:=runFrom formationProgram A tape q ac
  have ca : FormationContext a b n input sample scaled out width J ell entryCap (n*n) gamma:=
    formation_context_call q a b n input sample scaled out width J ell entryCap (n*n) gamma cq af
  let result : MachineState formationProgram:={a with pc:=900}
  have er : runFrom formationProgram A tape a 2=result:=formation_finish_steps A tape a apc ca.status
  have cr : FormationContext result b n input sample scaled out width J ell entryCap (n*n) gamma:=
    formation_context_call a result b n input sample scaled out width J ell entryCap (n*n) gamma ca
      ⟨ca.status,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have execution : runFrom formationProgram A tape s (dc+(7+(mc+(5+(ac+2)))))=result:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,ep,Operational.runFrom_add,Operational.runFrom_add,eq,Operational.runFrom_add]
    exact er
  refine ⟨dc+(7+(mc+(5+(ac+2)))),by nlinarith,?_⟩
  rw [execution]
  exact ⟨cr,rfl,abits.trans (mbits.trans (dbits.trans ready.bits)),avalues⟩

end SchurFormal.InitialFormationVM
