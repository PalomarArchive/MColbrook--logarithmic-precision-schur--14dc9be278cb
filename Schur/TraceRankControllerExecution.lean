module
public import Schur.TraceRankCalls
public section
namespace SchurFormal.TraceRankControllerVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

@[simp] theorem rank_code_0 : rankProgram.code 0=.natural 10 0 1 := by
  rw [rank_program_control 0 (by decide)];rfl
@[simp] theorem rank_code_1 : rankProgram.code 1=.jump 20 := by
  rw [rank_program_control 1 (by decide)];rfl
@[simp] theorem rank_code_2 : rankProgram.code 2=.jump 40 := by
  rw [rank_program_control 2 (by decide)];rfl
@[simp] theorem rank_code_72 : rankProgram.code 72=.naturalEqual 8 10 73 74 := by
  rw [rank_program_control 72 (by decide)];rfl
@[simp] theorem rank_code_73 : rankProgram.code 73=.naturalLess 3 9 75 74 := by
  rw [rank_program_control 73 (by decide)];rfl
@[simp] theorem rank_code_75 : rankProgram.code 75=.natural 8 1 74 := by
  rw [rank_program_control 75 (by decide)];rfl

theorem start_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (hpc : s.pc=0) (hs : s.status=.running) :
    runFrom rankProgram A tape s 2={s with pc:=20,naturals:=Function.update s.naturals 10 0} := by
  simp [runFrom,transition,hpc,hs]

theorem trace_to_rank_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (hpc : s.pc=34) (hs : s.status=.running) :
    runFrom rankProgram A tape s 2={s with pc:=40} := by
  simp [runFrom,transition,hpc,hs,rank_program_trace_return]

@[expose] def boundedRank (m : ℕ) (value : Option ℕ) : Option ℕ :=
  value.bind (fun r=>if r ≤ m then some r else none)

theorem finish_rank_steps {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (m : ℕ)
    (hpc : s.pc=71) (hs : s.status=.running) (hm : s.naturals 3=m)
    (hz : s.naturals 10=0) (hflag : s.naturals 8 ≤ 1) :
    ∃steps,steps ≤ 4 ∧
      (runFrom rankProgram A tape s steps).pc=74 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      controllerRankResult (runFrom rankProgram A tape s steps)=boundedRank m (controllerRankResult s) ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 ∧
      (runFrom rankProgram A tape s steps).memory=s.memory ∧
      (runFrom rankProgram A tape s steps).precision=s.precision ∧
      (runFrom rankProgram A tape s steps).usedBits=s.usedBits := by
  by_cases hf : s.naturals 8=0
  · by_cases hbad : m < s.naturals 9
    · refine ⟨4,by decide,?_⟩
      simp [runFrom,transition,hpc,hs,rank_program_rank_return,hf,hz,hm,hbad,
        controllerRankResult,boundedRank,Function.update_apply,show ¬s.naturals 9 ≤ m by omega]
    · refine ⟨3,by decide,?_⟩
      simp [runFrom,transition,hpc,hs,rank_program_rank_return,hf,hz,hm,hbad,
        controllerRankResult,boundedRank,show s.naturals 9 ≤ m by omega]
  · refine ⟨2,by decide,?_⟩
    simp [runFrom,transition,hpc,hs,rank_program_rank_return,hf,hz,
      controllerRankResult,boundedRank,hflag]

theorem trace_rank_entry_return {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap→Bool) (s : MachineState rankProgram) (b base : ℕ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hb : 2 ≤ b) (hmSmall : 2*m+1 < 2^b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hbase : s.naturals 4=base)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j) :
    ∃steps,steps ≤ 13*m+40 ∧
      (runFrom rankProgram A tape s steps).pc=74 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      controllerRankResult (runFrom rankProgram A tape s steps)=
        boundedRank m (TraceRank.traceRank b m (RoundedSum.roundedTrace b C)) ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 ∧
      (runFrom rankProgram A tape s steps).memory=s.memory ∧
      (runFrom rankProgram A tape s steps).precision=s.precision ∧
      (runFrom rankProgram A tape s steps).usedBits=s.usedBits := by
  let x : MachineState rankProgram := {s with pc:=20,naturals:=Function.update s.naturals 10 0}
  have hstart : runFrom rankProgram A tape s 2=x := start_steps A tape s hpc hs
  have hxM : x.naturals 3=m := by simp [x,Function.update_apply,hm]
  have hxBase : x.naturals 4=base := by simp [x,Function.update_apply,hbase]
  obtain ⟨tpc,ts,tvalue,tm,tp,tb,tn,tz⟩ := trace_call A tape x b base C rfl hs hp hxM hxBase hmem
  let y := runFrom rankProgram A tape x (8*m+6)
  let z : MachineState rankProgram := {y with pc:=40}
  have hbridge : runFrom rankProgram A tape y 2=z := trace_to_rank_steps A tape y tpc ts
  have hzZero : z.naturals 10=0 := by
    change y.naturals 10=0
    exact tz.trans (by simp [x])
  obtain ⟨rsteps,hrsteps,rpc,rs,rvalue,rflag,rn,rz,rm,rp,rb⟩ := rank_call A tape z b m
    (RoundedSum.roundedTrace b C) hb hmSmall rfl ts (tp.trans hp) tn tvalue
  let u := runFrom rankProgram A tape z rsteps
  obtain ⟨fsteps,hfsteps,fpc,fs,fvalue,fflag,fm,fp,fb⟩ := finish_rank_steps A tape u m
    rpc rs rn (rz.trans hzZero) rflag
  have hcompose : runFrom rankProgram A tape s (2+(8*m+6)+(2+(rsteps+fsteps)))=
      runFrom rankProgram A tape u fsteps := by
    rw [show 2+(8*m+6)+(2+(rsteps+fsteps))=2+((8*m+6)+(2+(rsteps+fsteps))) by omega,
      SchurFormal.Operational.runFrom_add,hstart,SchurFormal.Operational.runFrom_add,SchurFormal.Operational.runFrom_add,hbridge,SchurFormal.Operational.runFrom_add]
  refine ⟨2+(8*m+6)+(2+(rsteps+fsteps)),by omega,?_⟩
  rw [hcompose]
  refine ⟨fpc,fs,?_,fflag,?_,?_,?_⟩
  · exact fvalue.trans (congrArg (boundedRank m) rvalue)
  · exact fm.trans (rm.trans tm)
  · exact fp.trans (rp.trans tp)
  · exact fb.trans (rb.trans tb)

#print axioms start_steps
#print axioms trace_to_rank_steps
#print axioms finish_rank_steps
#print axioms trace_rank_entry_return
end SchurFormal.TraceRankControllerVM
