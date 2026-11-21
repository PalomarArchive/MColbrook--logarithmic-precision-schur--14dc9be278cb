module
public import Schur.TraceRankControllerNaturalBounds
public import Schur.MatrixMultiplyProgram
public section
namespace SchurFormal.TraceRankControllerVM
open SchurFormal.Operational SchurFormal.MultiplyVM
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem trace_rank_entry_natural_bounds {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap→Bool) (s : MachineState rankProgram) (b base : ℕ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hb : 2 ≤ b) (hmSmall : 2*m+1 < 2^b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hbase : s.naturals 4=base)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j)
    (M : ℕ) (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M)
    (hcap : base+2*m*m+1 ≤ M) (hmCap : m+2 ≤ M) :
    ∃steps,steps ≤ 13*m+40 ∧
      (runFrom rankProgram A tape s steps).pc=74 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      controllerRankResult (runFrom rankProgram A tape s steps)=
        boundedRank m (TraceRank.traceRank b m (RoundedSum.roundedTrace b C)) ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 ∧
      (runFrom rankProgram A tape s steps).memory=s.memory ∧
      (runFrom rankProgram A tape s steps).precision=s.precision ∧
      (runFrom rankProgram A tape s steps).usedBits=s.usedBits ∧
      (∀r,(runFrom rankProgram A tape s steps).naturals r ≤ M) ∧
      (∀t,t ≤ steps → ∀r,(runFrom rankProgram A tape s t).naturals r ≤ M) := by
  let x : MachineState rankProgram := {s with pc:=20,naturals:=Function.update s.naturals 10 0}
  have hstart : runFrom rankProgram A tape s 2=x := start_steps A tape s hpc hs
  have hxM : x.naturals 3=m := by simp [x,Function.update_apply,hm]
  have hxBase : x.naturals 4=base := by simp [x,Function.update_apply,hbase]
  have hStartPrefix := start_prefix_naturals A tape s M hpc hs hNat
  have hxNat : ∀r,x.naturals r ≤ M := by
    have hh := hStartPrefix 2 le_rfl
    rw [hstart] at hh
    exact hh
  have hTracePrefix := trace_call_naturals A tape x b m base M rfl hs hp hxM hxBase hxNat hM hcap
  obtain ⟨tpc,ts,tvalue,tm,tp,tb,tn,tz⟩ := trace_call A tape x b base C rfl hs hp hxM hxBase hmem
  let y := runFrom rankProgram A tape x (8*m+6)
  let z : MachineState rankProgram := {y with pc:=40}
  have hbridge : runFrom rankProgram A tape y 2=z := trace_to_rank_steps A tape y tpc ts
  have hzZero : z.naturals 10=0 := by
    change y.naturals 10=0
    exact tz.trans (by simp [x])
  have hzNat : ∀r,z.naturals r ≤ M := hTracePrefix (8*m+6) le_rfl
  obtain ⟨rsteps,hrsteps,rpc,rs,rvalue,rflag,rn,rz,rm,rp,rb,rreset,rprefix⟩ := rank_call_with_bounds A tape z b m
    (RoundedSum.roundedTrace b C) hb hmSmall rfl ts (tp.trans hp) tn tvalue M hzNat hmCap
  let u := runFrom rankProgram A tape z rsteps
  obtain ⟨fsteps,hfsteps,fpc,fs,fvalue,fflag,fm,fp,fb⟩ := finish_rank_steps A tape u m
    rpc rs rn (rz.trans hzZero) rflag
  have hFinishPrefix := finish_prefix_naturals A tape u m M rpc rs rn (rz.trans hzZero) hM rreset
  have hLast := prefix_naturals_append A tape z u rsteps fsteps M rfl rprefix
    (fun t ht=>hFinishPrefix t (ht.trans hfsteps))
  have hBridgePrefix := bridge_prefix_naturals A tape y M tpc ts
    (hTracePrefix (8*m+6) le_rfl)
  have hTail := prefix_naturals_append A tape y z 2 (rsteps+fsteps) M hbridge hBridgePrefix hLast
  have hTrace := prefix_naturals_append A tape x y (8*m+6) (2+(rsteps+fsteps)) M
    rfl hTracePrefix hTail
  have hWhole := prefix_naturals_append A tape s x 2 ((8*m+6)+(2+(rsteps+fsteps))) M
    hstart hStartPrefix hTrace
  have hcompose : runFrom rankProgram A tape s (2+(8*m+6)+(2+(rsteps+fsteps)))=
      runFrom rankProgram A tape u fsteps := by
    rw [show 2+(8*m+6)+(2+(rsteps+fsteps))=2+((8*m+6)+(2+(rsteps+fsteps))) by omega,
      SchurFormal.Operational.runFrom_add,hstart,SchurFormal.Operational.runFrom_add,SchurFormal.Operational.runFrom_add,hbridge,SchurFormal.Operational.runFrom_add]
  refine ⟨2+(8*m+6)+(2+(rsteps+fsteps)),by omega,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (try rw [hcompose])
  · exact fpc
  · exact fs
  · exact fvalue.trans (congrArg (boundedRank m) rvalue)
  · exact fflag
  · exact fm.trans (rm.trans tm)
  · exact fp.trans (rp.trans tp)
  · exact fb.trans (rb.trans tb)

  · exact hFinishPrefix fsteps hfsteps
  · intro t ht r
    have hwholeT : t ≤ 2+((8*m+6)+(2+(rsteps+fsteps))) := by omega
    exact hWhole t hwholeT r

#print axioms trace_rank_entry_natural_bounds
end SchurFormal.TraceRankControllerVM
