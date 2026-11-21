module
public import Schur.TraceRankControl
public section
namespace SchurFormal.TraceRankVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def differenceLoaded (b:ℕ) (v:ℝ) (k:ℕ)
    (s:MachineState rankProgram) : MachineState rankProgram :=
  {s with pc:=18,reals:=Function.update s.reals 8 (roundBits b (v-(k:ℝ)))}

@[expose] noncomputable def absoluteLoaded (b:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram :=
  {s with pc:=21,reals:=Function.update s.reals 9 (absFloat b (s.reals 8))}

@[expose] noncomputable def guardLoaded (b:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram :=
  {s with
    pc:=22
    reals:=Function.update s.reals 10
      (roundBits b (realValue (s.reals 4)*realValue (s.reals 9)))}

@[expose] noncomputable def finalized (k:ℕ) (s:MachineState rankProgram) :
    MachineState rankProgram :=
  if realValue (s.reals 10) ≤ 1 then
    {s with pc:=31,naturals:=Function.update s.naturals 9 k}
  else {s with pc:=31,naturals:=Function.update s.naturals 8 1}

@[expose] noncomputable def rankResult (s:MachineState rankProgram) : Option ℕ :=
  if s.naturals 8=0 then some (s.naturals 9) else none

theorem difference_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b k:ℕ) (v:ℝ) (hpc:s.pc=17) (hs:s.status=.running) (hp:s.precision=some b)
    (hv:realValue (s.reals 0)=v) (hk:realValue (s.reals 6)=(k:ℝ)) :
    runFrom rankProgram A tape s 1=differenceLoaded b v k s := by
  apply rank_state_ext
  all_goals simp [runFrom,transition,rankProgram,hpc,hs,hp,hv,hk,differenceLoaded,realOperation]

theorem absolute_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b:ℕ) (hpc:s.pc=18) (hs:s.status=.running) (hp:s.precision=some b)
    (hz:realValue (s.reals 5)=0) :
    runFrom rankProgram A tape s 2=absoluteLoaded b s := by
  by_cases hneg:realValue (s.reals 8)<0
  · apply rank_state_ext
    all_goals simp [runFrom,transition,rankProgram,hpc,hs,hp,hz,hneg,absoluteLoaded,absFloat,realOperation]
  · apply rank_state_ext
    all_goals simp [runFrom,transition,rankProgram,hpc,hs,hp,hz,hneg,absoluteLoaded,absFloat]

theorem guard_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b:ℕ) (hpc:s.pc=21) (hs:s.status=.running) (hp:s.precision=some b) :
    runFrom rankProgram A tape s 1=guardLoaded b s := by
  apply rank_state_ext
  all_goals simp [runFrom,transition,rankProgram,hpc,hs,hp,guardLoaded,realOperation]

theorem finalize_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (k:ℕ) (hpc:s.pc=22) (hs:s.status=.running) (h1:realValue (s.reals 3)=1)
    (hk:s.naturals 4=k) (hz:s.naturals 5=0) :
    runFrom rankProgram A tape s 2=finalized k s := by
  by_cases hg:realValue (s.reals 10) ≤ 1
  · have hn:¬1<realValue (s.reals 10) := by linarith
    apply rank_state_ext
    all_goals simp [runFrom,transition,rankProgram,hpc,hs,h1,hk,hz,finalized,hg,hn,naturalOperation]
  · have ht:1<realValue (s.reals 10) := by linarith
    apply rank_state_ext
    all_goals simp [runFrom,transition,rankProgram,hpc,hs,h1,finalized,hg,ht]

theorem finalized_result (s:MachineState rankProgram) (k:ℕ) (hflag:s.naturals 8=0) :
    rankResult (finalized k s)=
      (if realValue (s.reals 10) ≤ 1 then some k else none) := by
  by_cases hg:realValue (s.reals 10) ≤ 1
  · simp [finalized,rankResult,hg,hflag]
  · simp [finalized,rankResult,hg]

theorem guard_loaded_value (s:MachineState rankProgram) (b k:ℕ) (v:ℝ)
    (hb:2 ≤ b) (h3:realValue (s.reals 4)=3) :
    realValue ((guardLoaded b (absoluteLoaded b (differenceLoaded b v k s))).reals 10)=
      TraceRank.roundedRankGuard b v k := by
  simpa [guardLoaded,absoluteLoaded,differenceLoaded,guardFloat,h3] using guardFloat_value b hb v k

theorem candidate_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b k:ℕ) (v:ℝ) (hpc:s.pc=17) (hs:s.status=.running) (hp:s.precision=some b)
    (hv:realValue (s.reals 0)=v) (hk:realValue (s.reals 6)=(k:ℝ))
    (hz:realValue (s.reals 5)=0) (h1:realValue (s.reals 3)=1)
    (hindex:s.naturals 4=k) (hzero:s.naturals 5=0) :
    runFrom rankProgram A tape s 6=
      finalized k (guardLoaded b (absoluteLoaded b (differenceLoaded b v k s))) := by
  have hd:=difference_steps A tape s b k v hpc hs hp hv hk
  let d:=differenceLoaded b v k s
  have ha:=absolute_steps A tape d b rfl hs hp (by simpa [d,differenceLoaded] using hz)
  let a:=absoluteLoaded b d
  have hg:=guard_steps A tape a b rfl hs hp
  let g:=guardLoaded b a
  have hf:=finalize_steps A tape g k rfl hs
    (by simpa [g,guardLoaded,a,absoluteLoaded,d,differenceLoaded] using h1) hindex hzero
  rw [show (6:ℕ)=1+(2+(1+2)) by decide,runFrom_add,hd,runFrom_add,ha,runFrom_add,hg,hf]

theorem candidate_result {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b k:ℕ) (v:ℝ) (hb:2 ≤ b) (hpc:s.pc=17) (hs:s.status=.running) (hp:s.precision=some b)
    (hv:realValue (s.reals 0)=v) (hk:realValue (s.reals 6)=(k:ℝ))
    (hz:realValue (s.reals 5)=0) (h1:realValue (s.reals 3)=1)
    (h3:realValue (s.reals 4)=3) (hindex:s.naturals 4=k)
    (hzero:s.naturals 5=0) (hflag:s.naturals 8=0) :
    rankResult (runFrom rankProgram A tape s 6)=
      (if TraceRank.roundedRankGuard b v k ≤ 1 then some k else none) := by
  rw [candidate_steps A tape s b k v hpc hs hp hv hk hz h1 hindex hzero]
  rw [finalized_result (guardLoaded b (absoluteLoaded b (differenceLoaded b v k s))) k hflag,
    guard_loaded_value s b k v hb h3]

#print axioms difference_steps
#print axioms absolute_steps
#print axioms guard_steps
#print axioms finalize_steps
#print axioms finalized_result
#print axioms guard_loaded_value
#print axioms candidate_steps
#print axioms candidate_result
end SchurFormal.TraceRankVM
