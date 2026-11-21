module
public import Schur.InitialFormationSamplingReady
public import Schur.InitialFormationRootControl
public import Schur.InitialFormationSamplerFrame
public import Schur.InitialFormationPrepareFrame
public import Schur.InitialFormationNumericTotalFrame
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure FormationAllPathsReturn (initial current : MachineState formationProgram)
    (b n input sample scaled out width : ℕ) : Prop where
  pc : current.pc=900
  status : current.status=.running
  precision : current.precision=some b
  bits : current.usedBits ≤ initial.usedBits+2*width*(n*n)
  flag : current.naturals 143=0 ∨ current.naturals 143=1
  entries : current.naturals 137=0 ∨ current.naturals 137=n*n
  memory : ∀a,(a < input ∨ input+2*n*n≤a) → (a<sample ∨ sample+2*n*n≤a) →
    (a<scaled ∨ scaled+2*n*n≤a) → (a<out ∨ out+2*n*n≤a) → current.memory a=initial.memory a

theorem formation_total_steps_bound (n width J sampling numeric : ℕ)
    (hS : sampling≤512*(n*n)*(width+J+1)+10) (hN : numeric≤60*n*n+32) :
    (10*n*n+22)+(sampling+(12+numeric))≤1024*(n+1)^2*(width+J+1) := by
  have total : (10*n*n+22)+(sampling+(12+numeric))≤512*(n*n)*(width+J+1)+70*n*n+76:=by nlinarith
  have hL : 1≤width+J+1:=by omega
  have extra:=Nat.mul_le_mul_left (70*n*n+76) hL
  simp only [Nat.mul_one] at extra
  have split : (582*n*n+76)*(width+J+1)=512*(n*n)*(width+J+1)+(70*n*n+76)*(width+J+1):=by ring
  have intermediate : (10*n*n+22)+(sampling+(12+numeric))≤(582*n*n+76)*(width+J+1):=by rw [split];omega
  have base : 582*n*n+76≤1024*(n+1)^2:=by nlinarith
  exact intermediate.trans (Nat.mul_le_mul_right (width+J+1) base)

theorem formation_entry_all_paths {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState formationProgram) (b input sample scaled out width J ell : ℕ) (gamma : ℝ)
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
    (hn : 1≤n) (hOrder : (n:ℝ)^2*roundingUnit b≤1/4) :
    ∃steps≤1024*(n+1)^2*(width+J+1),
      FormationAllPathsReturn s (runFrom formationProgram A tape s steps) b n input sample scaled out width := by
  let prep:=10*n*n+22
  let p:=runFrom formationProgram A tape s prep
  have ready:=formation_prepare_sampler A tape s b input sample scaled out width J ell (n^3) gamma
    hpc hs hp hnative hi hg ht ho hw hJ hell hE hgamma h2 hpi
  have prepMemory:=formation_prepare_sampler_memory A tape s b input hpc hs hp hnative hi
  obtain ⟨sc,hsc,fq,qpc,qbits,qflag,qentries,qoutside⟩:=formation_sampler_all_paths_framed_call A tape p
    s.usedBits b width J ell (n*n) sample 0 (n^3) hell1 hem hb hwb hJpos ready.pc ready.context.status ready.context.precision
    ready.input3 ready.input4 ready.input5 ready.input6 ready.input7 ready.input8 ready.input9 ready.bits
    hcap ready.logTwo ready.pi hscaledError
  let q:=runFrom formationProgram A tape p sc
  have cq : FormationContext q b n input sample scaled out width J ell (n^3) 0 gamma:=
    formation_context_call p q b n input sample scaled out width J ell (n^3) 0 gamma ready.context fq
  have sampleMemory (a : ℕ) (ha : a<sample ∨ sample+2*n*n≤a) : q.memory a=p.memory a:=by
    apply qoutside a
    simpa only [Nat.mul_assoc] using ha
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
    obtain ⟨nc,hnc,tpc,tstatus,tprecision,tbits,tflag,tentries,toutside⟩:=formation_numeric_all_paths_framed A tape r
      b input sample scaled out width J ell (n^3) (n*n) gamma ar
    have execution : runFrom formationProgram A tape s (prep+(sc+(12+nc)))=runFrom formationProgram A tape r nc:=by
      rw [runFrom_add,runFrom_add,runFrom_add,er]
    refine ⟨prep+(sc+(12+nc)),formation_total_steps_bound n width J sc nc hsc hnc,?_⟩
    rw [execution]
    refine ⟨tpc,tstatus,tprecision,tbits.trans_le qbits,tflag,Or.inr tentries,?_⟩
    intro a haI haG haS haO
    exact (toutside a haS haO).trans ((sampleMemory a haG).trans (prepMemory a haI))
  · have execution : runFrom formationProgram A tape s (prep+(sc+4))=formationSampleRejected q:=by
      rw [runFrom_add,runFrom_add]
      exact formation_sample_reject_steps A tape q qpc cq.status accepted cq.zero cq.one
    have returnedEntry : q.naturals 8=0:=by simpa only [ite_eq_right accepted] using entries
    refine ⟨prep+(sc+4),?_,?_⟩
    · exact (show prep+(sc+4)≤prep+(sc+(12+0)) by omega).trans
        (formation_total_steps_bound n width J sc 0 hsc (by omega))
    · rw [execution]
      refine ⟨rfl,cq.status,cq.precision,qbits,Or.inr (by simp [formationSampleRejected]),?_,?_⟩
      · exact Or.inl (by simp [formationSampleRejected,returnedEntry])
      · intro a haI haG _ _
        exact (sampleMemory a haG).trans (prepMemory a haI)

end SchurFormal.InitialFormationVM
