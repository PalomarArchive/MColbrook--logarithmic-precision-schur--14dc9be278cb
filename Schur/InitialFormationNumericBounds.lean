module
public import Schur.InitialFormationComponentBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem formation_numeric_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (b input sample scaled out width J ell entryCap used M : ℕ) (gamma : ℝ)
    (ready : FormationArithmeticReady s b n input sample scaled out width J ell entryCap used gamma)
    (hM : 2≤M) (literal : NativeLiteralBound formationProgram M)
    (hNat : ∀r,s.naturals r≤M)
    (hI : input+2*n*n+1≤M) (hG : sample+2*n*n+1≤M)
    (hS : scaled+2*n*n+1≤M) (hO : out+2*n*n+1≤M) :
    ∃steps≤60*n*n+32,
      let result:=runFrom formationProgram A tape s steps
      result.pc=900 ∧ result.status=.running ∧ (∀r,result.naturals r≤M) ∧
        (∀t,t≤steps → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16)) := by
  have liftBound : ∀x:ℕ,x≤M → x≤M^(2^16):=fun _ h=>h.trans (Nat.le_self_pow (by decide) M)
  have hZ : 0+2*n*n+1≤M:=by omega
  obtain ⟨dc,hdc,df,dpc,_,_,dreset,dthrough⟩:=formation_component_all_paths_bounded_call .div false formationDivideEmbedding
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
    A tape s b (2*n*n) sample 0 scaled M ready.pc ready.context.status ready.context.precision
    ready.input3 ready.input4 ready.input5 ready.input6 hNat (by omega) (by omega) (by omega)
  let d:=runFrom formationProgram A tape s dc
  have cd : FormationContext d b n input sample scaled out width J ell entryCap used gamma:=
    formation_context_call s d b n input sample scaled out width J ell entryCap used gamma ready.context df
  by_cases success : d.naturals 11=0
  · let p:=formationScaleStart d
    have ep : runFrom formationProgram A tape d 7=p:=formation_scale_start_steps A tape d dpc cd.status success cd.zero cd.one
    have pNat:=formation_scale_start_natural_reset d M dreset
    have cp : FormationContext p b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call d p b n input sample scaled out width J ell entryCap used gamma cd (formation_scale_start_frame d cd.status)
    obtain ⟨mc,hmc,mf,mpc,_,_,mreset,mthrough⟩:=formation_component_all_paths_bounded_call .mul false formationScaleEmbedding
      (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
      A tape p b (2*n*n) scaled 0 scaled M rfl cp.status cp.precision
      (by change p.naturals 3=2*n*n;simp [p,formationScaleStart,cd.components])
      (by change p.naturals 4=scaled;simp [p,formationScaleStart,cd.scaledBase])
      (by change p.naturals 5=0;simp [p,formationScaleStart])
      (by change p.naturals 6=scaled;simp [p,formationScaleStart,cd.scaledBase]) pNat (by omega) (by omega) (by omega)
    let m:=runFrom formationProgram A tape p mc
    have cm : FormationContext m b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call p m b n input sample scaled out width J ell entryCap used gamma cp mf
    let q:=formationAddStart m
    have eq : runFrom formationProgram A tape m 5=q:=formation_add_start_steps A tape m mpc cm.status cm.zero
    have qNat:=formation_add_start_natural_reset m M mreset
    have cq : FormationContext q b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call m q b n input sample scaled out width J ell entryCap used gamma cm (formation_add_start_frame m cm.status)
    obtain ⟨ac,hac,af,apc,_,_,areset,athrough⟩:=formation_component_all_paths_bounded_call .add true formationAddEmbedding
      (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega) (fun _ h=>h)
      A tape q b (2*n*n) input scaled out M rfl cq.status cq.precision
      (by change q.naturals 3=2*n*n;simp [q,formationAddStart,cm.components])
      (by change q.naturals 4=input;simp [q,formationAddStart,cm.inputBase])
      (by change q.naturals 5=scaled;simp [q,formationAddStart,cm.scaledBase])
      (by change q.naturals 6=out;simp [q,formationAddStart,cm.outputBase]) qNat (by omega) (by omega) (by omega)
    let a:=runFrom formationProgram A tape q ac
    have ca : FormationContext a b n input sample scaled out width J ell entryCap used gamma:=
      formation_context_call q a b n input sample scaled out width J ell entryCap used gamma cq af
    have execution : runFrom formationProgram A tape s (dc+(7+(mc+(5+(ac+2)))))={a with pc:=900}:=by
      rw [runFrom_add,runFrom_add,ep,runFrom_add,runFrom_add,eq,runFrom_add]
      exact formation_finish_steps A tape a apc ca.status
    have aTail:=formation_control_prefix_naturals A tape a M hM literal areset
    have qTail:=prefix_naturals_append A tape q a ac 2 (M^(2^16)) rfl
      (fun t ht j=>liftBound _ (athrough t ht j)) (fun t ht j=>aTail t (by omega) j)
    have mTail:=prefix_naturals_append A tape m q 5 (ac+2) (M^(2^16)) eq
      (fun t ht j=>formation_control_prefix_naturals A tape m M hM literal mreset t (by omega) j) qTail
    have pTail:=prefix_naturals_append A tape p m mc (5+(ac+2)) (M^(2^16)) rfl
      (fun t ht j=>liftBound _ (mthrough t ht j)) mTail
    have dTail:=prefix_naturals_append A tape d p 7 (mc+(5+(ac+2))) (M^(2^16)) ep
      (fun t ht j=>formation_control_prefix_naturals A tape d M hM literal dreset t (by omega) j) pTail
    refine ⟨dc+(7+(mc+(5+(ac+2)))),by nlinarith,?_,?_,?_,?_⟩
    · rw [execution]
    · rw [execution];exact ca.status
    · rw [execution];exact areset
    · exact prefix_naturals_append A tape s d dc (7+(mc+(5+(ac+2)))) (M^(2^16)) rfl
        (fun t ht j=>liftBound _ (dthrough t ht j)) dTail
  · have execution : runFrom formationProgram A tape s (dc+3)=formationRejected d:=by
      rw [runFrom_add]
      exact formation_divide_reject_steps A tape d dpc cd.status success cd.one
    refine ⟨dc+3,by nlinarith,?_,?_,?_,?_⟩
    · rw [execution];rfl
    · rw [execution];exact cd.status
    · rw [execution];exact formation_rejected_natural_reset d M (by omega) dreset
    · exact prefix_naturals_append A tape s d dc 3 (M^(2^16)) rfl
        (fun t ht j=>liftBound _ (dthrough t ht j))
        (fun t ht j=>formation_control_prefix_naturals A tape d M hM literal dreset t (by omega) j)

end SchurFormal.InitialFormationVM



