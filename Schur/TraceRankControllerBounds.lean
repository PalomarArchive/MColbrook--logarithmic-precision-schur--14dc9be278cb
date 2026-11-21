module
public import Schur.TraceRankCalls
public import Schur.NativeSubroutineBounds
public section
namespace SchurFormal.TraceRankControllerVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem trace_call_naturals {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (b m base M : ℕ)
    (hpc : s.pc=20) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hbase : s.naturals 4=base)
    (hNat : ∀r,s.naturals r ≤ M) (hM : 2 ≤ M) (hcap : base+2*m*m+1 ≤ M) :
    ∀t,t ≤ 8*m+6 → ∀r,(runFrom rankProgram A tape s t).naturals r ≤ M := by
  let u := projectState traceEmbedding.toRegisterEmbedding 0 s
  obtain ⟨hret,hstatus,hvalue,hmemory,hprecision,hbits⟩ := TraceSumVM.trace_entry_return
    A tape u b m base rfl hs hp hm hbase
  have hSourceBound := TraceSumVM.trace_entry_all_naturals_bound A tape u b m base M
    rfl hs hp hm hbase (fun r=>hNat (traceEmbedding.naturals r)) hM hcap
  exact subroutine_prefix_naturals_bound traceEmbedding 14 0 rfl trace_active
    A tape s (8*m+6) M hpc hstatus hNat (fun t _=>hSourceBound t)

theorem rank_call_with_bounds {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (b m : ℕ) (v : ℝ)
    (hb : 2 ≤ b) (hm : 2*m+1 < 2^b)
    (hpc : s.pc=40) (hs : s.status=.running) (hp : s.precision=some b)
    (horder : s.naturals 3=m) (hv : realValue (s.reals 0)=v)
    (M : ℕ) (hNat : ∀r,s.naturals r ≤ M) (hcap : m+2 ≤ M) :
    ∃steps,steps ≤ 5*m+26 ∧
      (runFrom rankProgram A tape s steps).pc=71 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      controllerRankResult (runFrom rankProgram A tape s steps)=TraceRank.traceRank b m v ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 ∧
      (runFrom rankProgram A tape s steps).naturals 3=m ∧
      (runFrom rankProgram A tape s steps).naturals 10=s.naturals 10 ∧
      (runFrom rankProgram A tape s steps).memory=s.memory ∧
      (runFrom rankProgram A tape s steps).precision=s.precision ∧
      (runFrom rankProgram A tape s steps).usedBits=s.usedBits ∧
      (∀r,(runFrom rankProgram A tape s steps).naturals r ≤ M) ∧
      (∀t,t ≤ steps → ∀r,(runFrom rankProgram A tape s t).naturals r ≤ M) := by
  let u := projectState rankEmbedding.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,hstatus,hvalue,hflag⟩ := TraceRankVM.rank_entry_return A tape u
    b m v hb hm rfl hs hp horder hv
  obtain ⟨hpcEnd,hsEnd,hmEnd,hpEnd,hbEnd,hR,hN,hRealFrame,hNatFrame⟩ :=
    scalar_subroutine_call rankEmbedding 31 0 rfl rank_active rank_scalar A tape s steps
      hpc ⟨hret,hstatus⟩
  have hSourceBound := TraceRankVM.rank_entry_all_naturals_bound A tape u b m M
    rfl hs hp horder (fun r=>hNat (rankEmbedding.naturals r)) hcap
  have hPrefix := subroutine_prefix_naturals_bound rankEmbedding 31 0 rfl rank_active
    A tape s steps M hpc hstatus hNat (fun t _=>hSourceBound t)
  have hvalueEnd : controllerRankResult (runFrom rankProgram A tape s steps)=
      TraceRankVM.rankResult (runFrom TraceRankVM.rankProgram A tape u steps) := by
    unfold controllerRankResult TraceRankVM.rankResult
    have h8 : (runFrom rankProgram A tape s steps).naturals 8=
        (runFrom TraceRankVM.rankProgram A tape u steps).naturals 8 := hN 8
    have h9 : (runFrom rankProgram A tape s steps).naturals 9=
        (runFrom TraceRankVM.rankProgram A tape u steps).naturals 9 := hN 9
    rw [h8,h9]
  refine ⟨steps,hsteps,hpcEnd,hsEnd,hvalueEnd.trans hvalue,?_,?_,?_,hmEnd,hpEnd,hbEnd,?_,?_⟩
  · exact (hN 8).trans_le hflag
  · exact (hN 3).trans ((TraceRankVM.rank_natural_frame A tape u steps 3 (by decide)).trans horder)
  · exact hNatFrame 10 (by
      intro j heq
      have hv := congrArg Fin.val heq
      change 0+j.val=10 at hv
      have hj : j.val < 10 := j.isLt
      omega)

  · exact hPrefix steps le_rfl
  · exact hPrefix

#print axioms trace_call_naturals
#print axioms rank_call_with_bounds
end SchurFormal.TraceRankControllerVM
