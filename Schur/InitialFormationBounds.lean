module
public import Schur.InitialFormationPrepareBounds
public import Schur.InitialFormationSamplerBounds
public import Schur.InitialFormationNumericBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem formation_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState formationProgram) (b input sample scaled out width J ell M : ℕ) (gamma : ℝ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hnative : s.naturals 128=n) (hi : s.naturals 129=input) (hg : s.naturals 130=sample)
    (ht : s.naturals 131=scaled) (ho : s.naturals 132=out) (hw : s.naturals 133=width)
    (hJ : s.naturals 134=J) (hell : s.naturals 135=ell) (hE : s.naturals 136=n^3)
    (hgamma : realValue (s.reals 32)=gamma)
    (h2 : realValue (s.reals 33)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 34)=samplerRoundedPi b J)
    (hell1 : 1≤ell) (hem : ell≤width) (hb : 2≤b) (hwb : width≤b) (hJpos : 1≤J)
    (hcap : s.usedBits+2*width*(n*n)≤cap)
    (hscaledError : roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hn : 1≤n) (hOrder : (n:ℝ)^2*roundingUnit b≤1/4)
    (res : SamplerMatrixVM.MatrixNaturalResources M width J) (hNat : ∀r,s.naturals r≤M)
    (hI : input+2*n*n+1≤M) (hG : sample+2*n*n+1≤M)
    (hS : scaled+2*n*n+1≤M) (hO : out+2*n*n+1≤M) :
    ∃steps≤1024*(n+1)^2*(width+J+1),
      let result:=runFrom formationProgram A tape s steps
      result.pc=900 ∧ result.status=.running ∧ (∀r,result.naturals r≤M) ∧
        (∀t,t≤steps → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16)) := by
  have literal:=formation_literal_bound M res.two res.matrixLiteral
  let prep:=10*n*n+22
  let p:=runFrom formationProgram A tape s prep
  have ready:=formation_prepare_sampler A tape s b input sample scaled out width J ell (n^3) gamma
    hpc hs hp hnative hi hg ht ho hw hJ hell hE hgamma h2 hpi
  have prepBounds:=formation_prepare_natural_bounds A tape s b input M hpc hs hp hnative hi
    res.two literal hNat (by omega)
  obtain ⟨sc,hsc,fq,qpc,qbits,qflag,qentries,qreset,qthrough⟩:=formation_sampler_all_paths_bounded_call A tape p
    s.usedBits b width J ell (n*n) sample 0 (n^3) M hell1 hem hb hwb hJpos ready.pc ready.context.status ready.context.precision
    ready.input3 ready.input4 ready.input5 ready.input6 ready.input7 ready.input8 ready.input9 ready.bits
    hcap ready.logTwo ready.pi hscaledError res prepBounds.2 (by nlinarith) (by nlinarith)
  let q:=runFrom formationProgram A tape p sc
  have cq : FormationContext q b n input sample scaled out width J ell (n^3) 0 gamma:=
    formation_context_call p q b n input sample scaled out width J ell (n^3) 0 gamma ready.context fq
  have entries : q.naturals 8=(if q.naturals 15=0 then 0+n*n else 0):=qentries
  by_cases accepted : q.naturals 15=0
  · let r:=formationDivideStart q b
    have hcast:=formationOrder_exact b hb n hn hOrder
    have actualCast : realValue (roundBits b (q.naturals 128:ℝ))=(q.naturals 128:ℝ):=by rw [cq.order];exact hcast
    have actualRoot : realValue (formationRootFloat b (q.naturals 128))≠0:=by
      rw [cq.order,formation_root_float_value b n hcast]
      exact (formationRoot_bounds b hb n hn).2.1.ne'
    have er : runFrom formationProgram A tape q 12=r:=formation_divide_start_steps A tape q b
      qpc cq.status cq.precision accepted cq.zero cq.one actualCast actualRoot
    have returnedEntry : q.naturals 8=n*n:=by simpa only [accepted,ite_true,Nat.zero_add] using entries
    have cr : FormationContext r b n input sample scaled out width J ell (n^3) (n*n) gamma:=by
      simpa only [r,returnedEntry] using formation_divide_start_context q b n input sample scaled out width J ell (n^3) 0 gamma cq
    have ar : FormationArithmeticReady r b n input sample scaled out width J ell (n^3) (n*n) gamma:=
      ⟨cr,rfl,
        by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,cq.components],
        by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,cq.sampleBase],
        by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted],
        by simp [r,formationDivideStart,formationCoefficientReady,formationRootLoaded,formationCounted,cq.scaledBase]⟩
    have rNat:=formation_divide_start_natural_reset q b M qreset
    obtain ⟨nc,hnc,tpc,tstatus,treset,tthrough⟩:=formation_numeric_natural_bounds A tape r
      b input sample scaled out width J ell (n^3) (n*n) M gamma ar res.two literal rNat hI hG hS hO
    have execution : runFrom formationProgram A tape s (prep+(sc+(12+nc)))=runFrom formationProgram A tape r nc:=by
      rw [runFrom_add,runFrom_add,runFrom_add,er]
    have qTail:=prefix_naturals_append A tape q r 12 nc (M^(2^16)) er
      (fun t ht j=>formation_control_prefix_naturals A tape q M res.two literal qreset t (by omega) j) tthrough
    have pTail:=prefix_naturals_append A tape p q sc (12+nc) (M^(2^16)) rfl qthrough qTail
    refine ⟨prep+(sc+(12+nc)),formation_total_steps_bound n width J sc nc hsc hnc,?_,?_,?_,?_⟩
    · rw [execution];exact tpc
    · rw [execution];exact tstatus
    · rw [execution];exact treset
    · exact prefix_naturals_append A tape s p prep (sc+(12+nc)) (M^(2^16)) rfl prepBounds.1 pTail
  · have execution : runFrom formationProgram A tape s (prep+(sc+4))=formationSampleRejected q:=by
      rw [runFrom_add,runFrom_add]
      exact formation_sample_reject_steps A tape q qpc cq.status accepted cq.zero cq.one
    have qTail:=formation_control_prefix_naturals A tape q M res.two literal qreset
    have pTail:=prefix_naturals_append A tape p q sc 4 (M^(2^16)) rfl qthrough
      (fun t ht j=>qTail t (by omega) j)
    refine ⟨prep+(sc+4),?_,?_,?_,?_,?_⟩
    · exact (show prep+(sc+4)≤prep+(sc+(12+0)) by omega).trans
        (formation_total_steps_bound n width J sc 0 hsc (by omega))
    · rw [execution];rfl
    · rw [execution];exact cq.status
    · rw [execution];exact formation_sample_rejected_natural_reset q M (by omega) qreset
    · exact prefix_naturals_append A tape s p prep (sc+4) (M^(2^16)) rfl prepBounds.1 pTail

theorem formation_all_naturals_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (steps M : ℕ)
    (hpc : (runFrom formationProgram A tape s steps).pc=900)
    (through : ∀t,t≤steps → ∀r,(runFrom formationProgram A tape s t).naturals r≤M) :
    ∀t,∀r,(runFrom formationProgram A tape s t).naturals r≤M :=
  runFrom_bound_of_active_return A tape s steps M 900 0 formation_code_900 hpc through

end SchurFormal.InitialFormationVM


