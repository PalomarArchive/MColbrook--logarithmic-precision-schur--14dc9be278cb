module
public import Schur.TraceRankLayout
public import Schur.RoundedTraceBounds
public import Schur.TraceRankBounds
public import Schur.ScalarSubroutineCall
public section
namespace SchurFormal.TraceRankControllerVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem trace_scalar (pc : Fin (TraceSumVM.traceProgram.extraLabels+1)) :
    ScalarOnly (TraceSumVM.traceProgram.code pc) := by
  fin_cases pc <;> simp [TraceSumVM.traceProgram,ScalarOnly]

theorem rank_scalar (pc : Fin (TraceRankVM.rankProgram.extraLabels+1)) :
    ScalarOnly (TraceRankVM.rankProgram.code pc) := by
  fin_cases pc <;> simp [TraceRankVM.rankProgram,ScalarOnly]

theorem trace_call {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (b base : ℕ) (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=20) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hbase : s.naturals 4=base)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    (runFrom rankProgram A tape s (8*m+6)).pc=34 ∧
      (runFrom rankProgram A tape s (8*m+6)).status=.running ∧
      realValue ((runFrom rankProgram A tape s (8*m+6)).reals 0)=RoundedSum.roundedTrace b C ∧
      (runFrom rankProgram A tape s (8*m+6)).memory=s.memory ∧
      (runFrom rankProgram A tape s (8*m+6)).precision=s.precision ∧
      (runFrom rankProgram A tape s (8*m+6)).usedBits=s.usedBits ∧
      (runFrom rankProgram A tape s (8*m+6)).naturals 3=m ∧
      (runFrom rankProgram A tape s (8*m+6)).naturals 10=s.naturals 10 := by
  let u := projectState traceEmbedding.toRegisterEmbedding 0 s
  obtain ⟨hret,hstatus,hvalue,hmemSource,hprec,hbits,ha⟩ := TraceSumVM.trace_matrix_return
    A tape u b base C rfl hs hp hm hbase hmem
  obtain ⟨hpcEnd,hsEnd,hmEnd,hpEnd,hbEnd,hR,hN,hRealFrame,hNatFrame⟩ :=
    scalar_subroutine_call traceEmbedding 14 0 rfl trace_active trace_scalar A tape s (8*m+6)
      hpc ⟨hret,hstatus⟩
  refine ⟨hpcEnd,hsEnd,(congrArg realValue (hR 0)).trans hvalue,hmEnd,hpEnd,hbEnd,?_,?_⟩
  · exact (hN 3).trans ((TraceSumVM.trace_natural_frame A tape u (8*m+6) 3 (by decide)).trans hm)
  · exact hNatFrame 10 (by
      intro j heq
      have hv := congrArg Fin.val heq
      change 0+j.val=10 at hv
      have hj : j.val < 10 := j.isLt
      omega)

@[expose] def controllerRankResult (s : MachineState rankProgram) : Option ℕ :=
  if s.naturals 8=0 then some (s.naturals 9) else none

theorem rank_call {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (b m : ℕ) (v : ℝ)
    (hb : 2 ≤ b) (hm : 2*m+1 < 2^b)
    (hpc : s.pc=40) (hs : s.status=.running) (hp : s.precision=some b)
    (horder : s.naturals 3=m) (hv : realValue (s.reals 0)=v) :
    ∃steps,steps ≤ 5*m+26 ∧
      (runFrom rankProgram A tape s steps).pc=71 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      controllerRankResult (runFrom rankProgram A tape s steps)=TraceRank.traceRank b m v ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 ∧
      (runFrom rankProgram A tape s steps).naturals 3=m ∧
      (runFrom rankProgram A tape s steps).naturals 10=s.naturals 10 ∧
      (runFrom rankProgram A tape s steps).memory=s.memory ∧
      (runFrom rankProgram A tape s steps).precision=s.precision ∧
      (runFrom rankProgram A tape s steps).usedBits=s.usedBits := by
  let u := projectState rankEmbedding.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,hstatus,hvalue,hflag⟩ := TraceRankVM.rank_entry_return A tape u
    b m v hb hm rfl hs hp horder hv
  obtain ⟨hpcEnd,hsEnd,hmEnd,hpEnd,hbEnd,hR,hN,hRealFrame,hNatFrame⟩ :=
    scalar_subroutine_call rankEmbedding 31 0 rfl rank_active rank_scalar A tape s steps
      hpc ⟨hret,hstatus⟩
  have hvalueEnd : controllerRankResult (runFrom rankProgram A tape s steps)=
      TraceRankVM.rankResult (runFrom TraceRankVM.rankProgram A tape u steps) := by
    unfold controllerRankResult TraceRankVM.rankResult
    have h8 : (runFrom rankProgram A tape s steps).naturals 8=
        (runFrom TraceRankVM.rankProgram A tape u steps).naturals 8 := hN 8
    have h9 : (runFrom rankProgram A tape s steps).naturals 9=
        (runFrom TraceRankVM.rankProgram A tape u steps).naturals 9 := hN 9
    rw [h8,h9]
  refine ⟨steps,hsteps,hpcEnd,hsEnd,hvalueEnd.trans hvalue,?_,?_,?_,hmEnd,hpEnd,hbEnd⟩
  · exact (hN 8).trans_le hflag
  · exact (hN 3).trans ((TraceRankVM.rank_natural_frame A tape u steps 3 (by decide)).trans horder)
  · exact hNatFrame 10 (by
      intro j heq
      have hv := congrArg Fin.val heq
      change 0+j.val=10 at hv
      have hj : j.val < 10 := j.isLt
      omega)

#print axioms trace_scalar
#print axioms rank_scalar
#print axioms trace_call
#print axioms rank_call
end SchurFormal.TraceRankControllerVM
