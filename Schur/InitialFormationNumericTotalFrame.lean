module
public import Schur.InitialFormationComponentFrame
public import Schur.InitialFormationNumericTotal
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem formation_numeric_all_paths_framed {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b input sample scaled out width J ell entryCap used : ℕ) (gamma : ℝ)
    (ready : FormationArithmeticReady s b n input sample scaled out width J ell entryCap used gamma) :
    ∃steps≤60*n*n+32,
      let result:=runFrom formationProgram A tape s steps
      result.pc=900 ∧ result.status=.running ∧ result.precision=some b ∧ result.usedBits=s.usedBits ∧
        (result.naturals 143=0 ∨ result.naturals 143=1) ∧ result.naturals 137=used ∧
        ∀a,(a<scaled ∨ scaled+2*n*n≤a) → (a<out ∨ out+2*n*n≤a) → result.memory a=s.memory a := by
  obtain ⟨dc,hdc,df,dpc,dbits,_,doutside⟩:=formation_component_all_paths_framed_call .div false formationDivideEmbedding
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
    A tape s b (2*n*n) sample 0 scaled ready.pc ready.context.status ready.context.precision
    ready.input3 ready.input4 ready.input5 ready.input6
  let d:=runFrom formationProgram A tape s dc
  have cd : FormationContext d b n input sample scaled out width J ell entryCap used gamma:=
    formation_context_call s d b n input sample scaled out width J ell entryCap used gamma ready.context df
  by_cases success : d.naturals 11=0
  · let p:=formationScaleStart d
    have ep : runFrom formationProgram A tape d 7=p:=formation_scale_start_steps A tape d dpc cd.status success cd.zero cd.one
    have cp : FormationContext p b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call d p b n input sample scaled out width J ell entryCap used gamma cd (formation_scale_start_frame d cd.status)
    obtain ⟨mc,hmc,mf,mpc,mbits,_,moutside⟩:=formation_component_all_paths_framed_call .mul false formationScaleEmbedding
      (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
      A tape p b (2*n*n) scaled 0 scaled rfl cp.status cp.precision
      (by change p.naturals 3=2*n*n;simp [p,formationScaleStart,cd.components])
      (by change p.naturals 4=scaled;simp [p,formationScaleStart,cd.scaledBase])
      (by change p.naturals 5=0;simp [p,formationScaleStart])
      (by change p.naturals 6=scaled;simp [p,formationScaleStart,cd.scaledBase])
    let m:=runFrom formationProgram A tape p mc
    have cm : FormationContext m b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call p m b n input sample scaled out width J ell entryCap used gamma cp mf
    let q:=formationAddStart m
    have eq : runFrom formationProgram A tape m 5=q:=formation_add_start_steps A tape m mpc cm.status cm.zero
    have cq : FormationContext q b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call m q b n input sample scaled out width J ell entryCap used gamma cm (formation_add_start_frame m cm.status)
    obtain ⟨ac,hac,af,apc,abits,_,aoutside⟩:=formation_component_all_paths_framed_call .add true formationAddEmbedding
      (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
      A tape q b (2*n*n) input scaled out rfl cq.status cq.precision
      (by change q.naturals 3=2*n*n;simp [q,formationAddStart,cm.components])
      (by change q.naturals 4=input;simp [q,formationAddStart,cm.inputBase])
      (by change q.naturals 5=scaled;simp [q,formationAddStart,cm.scaledBase])
      (by change q.naturals 6=out;simp [q,formationAddStart,cm.outputBase])
    let a:=runFrom formationProgram A tape q ac
    have ca : FormationContext a b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call q a b n input sample scaled out width J ell entryCap used gamma cq af
    have execution : runFrom formationProgram A tape s (dc+(7+(mc+(5+(ac+2)))))={a with pc:=900}:=by
      rw [runFrom_add,runFrom_add,ep,runFrom_add,runFrom_add,eq,runFrom_add]
      exact formation_finish_steps A tape a apc ca.status
    refine ⟨dc+(7+(mc+(5+(ac+2)))),by nlinarith,?_⟩
    rw [execution]
    refine ⟨rfl,ca.status,ca.precision,abits.trans (mbits.trans dbits),Or.inl ca.flag,ca.used,?_⟩
    intro address hs ho
    exact (aoutside address ho).trans ((moutside address hs).trans (doutside address hs))
  · have execution : runFrom formationProgram A tape s (dc+3)=formationRejected d:=by
      rw [runFrom_add]
      exact formation_divide_reject_steps A tape d dpc cd.status success cd.one
    refine ⟨dc+3,by nlinarith,?_⟩
    rw [execution]
    exact ⟨rfl,cd.status,cd.precision,dbits,Or.inr (by simp [formationRejected]),
      by simpa [formationRejected] using cd.used,fun address hs _=>doutside address hs⟩

end SchurFormal.InitialFormationVM
