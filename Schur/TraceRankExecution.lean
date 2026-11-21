module
public import Schur.TraceRankGuard
public section
namespace SchurFormal.TraceRankVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem finalized_pc (s:MachineState rankProgram) (k:ℕ) : (finalized k s).pc=31 := by
  unfold finalized
  split <;> rfl

theorem finalized_status (s:MachineState rankProgram) (k:ℕ) :
    (finalized k s).status=s.status := by
  unfold finalized
  split <;> rfl

theorem finalized_flag_le (s:MachineState rankProgram) (k:ℕ) (hflag:s.naturals 8=0) :
    (finalized k s).naturals 8 ≤ 1 := by
  unfold finalized
  split <;> simp [hflag]

@[expose] noncomputable def chosen (b k:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram := {thresholdLoaded b k s with pc:=17}

theorem choose_one_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (hpc:s.pc=14) (hs:s.status=.running)
    (hcmp:realValue (s.reals 0)<realValue (s.reals 7)) :
    runFrom rankProgram A tape s 1={s with pc:=17} := by
  simp [runFrom,transition,rankProgram,hpc,hs,hcmp]

theorem choose_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m k:ℕ) (v:ℝ) (h:RankReady s b m k v) (hb:2 ≤ b)
    (hm:2*m+1<2^b) (hk:k ≤ m) (hcmp:v<(k:ℝ)+1/2) :
    runFrom rankProgram A tape s 4=chosen b k s := by
  have hload:=threshold_load_steps A tape s b m k v h (by omega)
  have hvalue:=threshold_loaded_value s b m k v h hb hm hk
  have hv:realValue ((thresholdLoaded b k s).reals 0)=v := by simp [thresholdLoaded,h.value]
  rw [show (4:ℕ)=3+1 by decide,runFrom_add,hload]
  exact choose_one_step A tape (thresholdLoaded b k s) rfl h.status (by rw [hv,hvalue];exact hcmp)

theorem found_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m k:ℕ) (v:ℝ) (h:RankReady s b m k v) (hb:2 ≤ b)
    (hm:2*m+1<2^b) (hk:k ≤ m) (hcmp:v<(k:ℝ)+1/2) :
    (runFrom rankProgram A tape s 10).pc=31 ∧
      (runFrom rankProgram A tape s 10).status=.running ∧
      rankResult (runFrom rankProgram A tape s 10)=
        (if TraceRank.roundedRankGuard b v k ≤ 1 then some k else none) ∧
      (runFrom rankProgram A tape s 10).naturals 8 ≤ 1 := by
  let c:=chosen b k s
  have hc:=choose_steps A tape s b m k v h hb hm hk hcmp
  have hv0:realValue (c.reals 0)=v := by simp [c,chosen,thresholdLoaded,h.value]
  have hvk:realValue (c.reals 6)=(k:ℝ) := by
    simpa [c,chosen,thresholdLoaded] using rank_integer_exact b m k hb hm hk
  have hz:realValue (c.reals 5)=0 := by simp [c,chosen,thresholdLoaded,h.zero]
  have h1:realValue (c.reals 3)=1 := by simp [c,chosen,thresholdLoaded,h.one]
  have h3:realValue (c.reals 4)=3 := by simp [c,chosen,thresholdLoaded,h.three]
  have hcan:=candidate_steps A tape c b k v rfl h.status h.precision hv0 hvk hz h1 h.index h.zeroNat
  have hres:=candidate_result A tape c b k v hb rfl h.status h.precision
    hv0 hvk hz h1 h3 h.index h.zeroNat h.flag
  let g:=guardLoaded b (absoluteLoaded b (differenceLoaded b v k c))
  rw [show (10:ℕ)=4+6 by decide,runFrom_add,hc]
  refine ⟨?_,?_,hres,?_⟩
  · rw [hcan]
    exact finalized_pc g k
  · rw [hcan,finalized_status]
    exact h.status
  · rw [hcan]
    exact finalized_flag_le g k h.flag

theorem exhausted_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m k:ℕ) (v:ℝ) (h:RankReady s b m k v) (hk:m+1 ≤ k) :
    runFrom rankProgram A tape s 2=
      {s with pc:=31,naturals:=Function.update s.naturals 8 1} := by
  have hn:¬k<m+1 := by omega
  simp [runFrom,transition,rankProgram,h.pc,h.status,h.index,h.limit,hn]

theorem rank_scan_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (fuel:ℕ)
    (s:MachineState rankProgram) (b m k:ℕ) (v:ℝ)
    (h:RankReady s b m k v) (hfuel:k+fuel=m+1)
    (hb:2 ≤ b) (hm:2*m+1<2^b) :
    ∃steps,steps ≤ 5*fuel+10 ∧
      (runFrom rankProgram A tape s steps).pc=31 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      rankResult (runFrom rankProgram A tape s steps)=
        (TraceRank.rankScan v fuel k).bind
          (fun r=>if TraceRank.roundedRankGuard b v r ≤ 1 then some r else none) ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 := by
  induction fuel generalizing s k with
  | zero=>
    refine ⟨2,by omega,?_⟩
    rw [exhausted_steps A tape s b m k v h (by omega)]
    exact ⟨rfl,h.status,by simp [rankResult,TraceRank.rankScan],by simp⟩
  | succ fuel ih=>
    have hk:k ≤ m := by omega
    by_cases hcmp:v<(k:ℝ)+1/2
    · have hout:=found_return A tape s b m k v h hb hm hk hcmp
      exact ⟨10,by omega,hout.1,hout.2.1,by
        rw [TraceRank.rankScan,if_pos hcmp]
        exact hout.2.2.1,hout.2.2.2⟩
    · obtain ⟨steps,hsteps,hpc,hs,hres,hflag⟩:=ih (skipped b k s) (k+1)
        (skipped_ready s b m k v h) (by omega)
      refine ⟨5+steps,by omega,?_⟩
      rw [runFrom_add,skip_steps A tape s b m k v h hb hm hk hcmp]
      exact ⟨hpc,hs,by rw [TraceRank.rankScan,if_neg hcmp];exact hres,hflag⟩

theorem lower_accepted_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (hpc:s.pc=10) (hs:s.status=.running)
    (hcmp:¬realValue (s.reals 0)<realValue (s.reals 2)) :
    runFrom rankProgram A tape s 1={s with pc:=11} := by
  simp [runFrom,transition,rankProgram,hpc,hs,hcmp]

theorem lower_rejected_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (hpc:s.pc=10) (hs:s.status=.running)
    (hcmp:realValue (s.reals 0)<realValue (s.reals 2)) :
    runFrom rankProgram A tape s 2={s with pc:=31,naturals:=Function.update s.naturals 8 1} := by
  simp [runFrom,transition,rankProgram,hpc,hs,hcmp]

theorem rank_entry_return {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m:ℕ) (v:ℝ) (hb:2 ≤ b) (hm:2*m+1<2^b)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (horder:s.naturals 3=m) (hv:realValue (s.reals 0)=v) :
    ∃steps,steps ≤ 5*m+26 ∧
      (runFrom rankProgram A tape s steps).pc=31 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      rankResult (runFrom rankProgram A tape s steps)=TraceRank.traceRank b m v ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 := by
  let u:=initialized b s
  have hinit:=initialize_steps A tape s b hpc hs hp
  have hready:=initialize_ready s b m v hb hs hp horder hv
  have hv0:realValue (u.reals 0)=v := by simp [u,initialized,nativeInitialized,constantsLoaded,hv]
  have hv2:realValue (u.reals 2)= -(1/2) := hready.negHalf
  by_cases hbelow:v< -(1/2:ℝ)
  · have hrejected:=lower_rejected_steps A tape u rfl hs (by rw [hv0,hv2];exact hbelow)
    refine ⟨10+2,by omega,?_⟩
    rw [runFrom_add,hinit,hrejected]
    exact ⟨rfl,hs,by rw [TraceRank.traceRank,TraceRank.rankSearch,if_pos hbelow];simp [rankResult],by simp⟩
  · have haccepted:=lower_accepted_steps A tape u rfl hs (by rw [hv0,hv2];exact hbelow)
    obtain ⟨steps,hsteps,hret,hstatus,hres,hflag⟩:=rank_scan_return A tape (m+1)
      ({u with pc:=11}) b m 0 v hready (by omega) hb hm
    refine ⟨10+(1+steps),by omega,?_⟩
    rw [runFrom_add,hinit,runFrom_add,haccepted]
    exact ⟨hret,hstatus,by rw [TraceRank.traceRank,TraceRank.rankSearch,if_neg hbelow];exact hres,hflag⟩

#print axioms finalized_pc
#print axioms finalized_status
#print axioms finalized_flag_le
#print axioms choose_one_step
#print axioms choose_steps
#print axioms found_return
#print axioms exhausted_steps
#print axioms rank_scan_return
#print axioms lower_accepted_steps
#print axioms lower_rejected_steps
#print axioms rank_entry_return
end SchurFormal.TraceRankVM
