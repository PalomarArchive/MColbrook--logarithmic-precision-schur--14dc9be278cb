module
public import Schur.RoundedTraceExecution
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.TraceSumVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem trace_diagonal_index_bound (m i:ℕ) (hi:i<m) : m*i+i<m*m := by
  have hp:=Nat.mul_le_mul_left (m+1) (Nat.succ_le_of_lt hi)
  nlinarith

structure TraceBounded (s:MachineState traceProgram) (b M:ℕ) : Prop where
  naturals:∀r,s.naturals r ≤ M
  index:s.naturals 5 ≤ s.naturals 3
  capacity:s.naturals 4+2*s.naturals 3*s.naturals 3+1 ≤ M
  zero:s.naturals 6=0
  one:s.naturals 7=1
  two:s.naturals 8=2
  precision:s.precision=some b
  pc:5 ≤ s.pc.val
  phase:6 ≤ s.pc.val → s.pc.val ≤ 12 → s.naturals 5<s.naturals 3
  address7:s.pc.val=7 → s.naturals 9=s.naturals 3*s.naturals 5
  address8:s.pc.val=8 → s.naturals 9=s.naturals 3*s.naturals 5+s.naturals 5
  address9:s.pc.val=9 → s.naturals 9=(s.naturals 3*s.naturals 5+s.naturals 5)*2
  addressRead:10 ≤ s.pc.val → s.pc.val ≤ 12 →
    s.naturals 9=(s.naturals 3*s.naturals 5+s.naturals 5)*2+s.naturals 4

theorem trace_bounded_initialize (s:MachineState traceProgram) (b m base M:ℕ)
    (hm:s.naturals 3=m) (hb:s.naturals 4=base) (hp:s.precision=some b)
    (hM:∀r,s.naturals r ≤ M) (h2:2 ≤ M) (hcap:base+2*m*m+1 ≤ M) :
    TraceBounded (initialized b s) b M := by
  constructor
  · intro r
    simp only [initialized,Function.update_apply]
    split_ifs <;> first | exact hM _ | omega
  all_goals simp [initialized,traceProgram,hm,hb,hp]
  all_goals omega

theorem trace_bounded_transition {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState traceProgram) (b M:ℕ) (h:TraceBounded s b M) :
    TraceBounded (transition traceProgram A tape s) b M := by
  by_cases hs:s.status=.running
  · have hM:=h.naturals
    have hi:=h.index
    have hc:=h.capacity
    have hz:=h.zero
    have h1:=h.one
    have h2:=h.two
    have hp:=h.precision
    have hpc:=h.pc
    have hphase:=h.phase
    generalize heq:s.pc=pc
    have hpc':5 ≤ pc.val := by simpa [heq] using hpc
    have hphase':6 ≤ pc.val → pc.val ≤ 12 → s.naturals 5<s.naturals 3 := by
      simpa [heq] using hphase
    have ha7:pc.val=7 → s.naturals 9=s.naturals 3*s.naturals 5 := by
      simpa [heq] using h.address7
    have ha8:pc.val=8 → s.naturals 9=s.naturals 3*s.naturals 5+s.naturals 5 := by
      simpa [heq] using h.address8
    have ha9:pc.val=9 → s.naturals 9=(s.naturals 3*s.naturals 5+s.naturals 5)*2 := by
      simpa [heq] using h.address9
    have haRead:10 ≤ pc.val → pc.val ≤ 12 →
        s.naturals 9=(s.naturals 3*s.naturals 5+s.naturals 5)*2+s.naturals 4 := by
      simpa [heq] using h.addressRead
    fin_cases pc <;> norm_num at hpc'
    all_goals norm_num at ha7 ha8 ha9 haRead
    all_goals try have hlt:s.naturals 5<s.naturals 3:=hphase' (by decide) (by decide)
    all_goals try have hflat:=trace_diagonal_index_bound _ _ hlt
    all_goals simp [transition,traceProgram,hs,heq,hp,naturalOperation,hz,h1,h2]
    all_goals (try split_ifs) <;> constructor
    all_goals
      first
      | (intro r;simp [traceProgram,Function.update_apply] <;> (try split_ifs) <;>
          first | exact hM _ | nlinarith)
      | (simp [traceProgram,Function.update_apply] <;> (try split_ifs) <;> nlinarith)
  · cases hstatus:s.status <;> simp_all [transition]

theorem trace_bounded_runFrom {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState traceProgram) (b M k:ℕ) (h:TraceBounded s b M) :
    TraceBounded (runFrom traceProgram A tape s k) b M := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact trace_bounded_transition A tape _ b M ih

theorem trace_entry_all_naturals_bound {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState traceProgram) (b m base M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hbase:s.naturals 4=base)
    (hM:∀r,s.naturals r ≤ M) (h2:2 ≤ M) (hcap:base+2*m*m+1 ≤ M) :
    ∀k,∀r,(runFrom traceProgram A tape s k).naturals r ≤ M := by
  intro k
  by_cases hk:k<5
  · interval_cases k <;> intro r
    all_goals simp [runFrom,transition,traceProgram,hpc,hs,hp,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | omega)
  · have hrun:runFrom traceProgram A tape s k=
        runFrom traceProgram A tape (initialized b s) (k-5) := by
      nth_rw 1 [show k=5+(k-5) by omega]
      rw [runFrom_add,initialize_steps A tape s b hpc hs hp]
    rw [hrun]
    exact (trace_bounded_runFrom A tape _ b M (k-5)
      (trace_bounded_initialize s b m base M hm hbase hp hM h2 hcap)).naturals

theorem trace_natural_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState traceProgram) (k:ℕ) (r:Fin 10) (hr:r.val<5) :
    (runFrom traceProgram A tape s k).naturals r=s.naturals r := by
  apply runFrom_natural_frame
  intro j hj
  generalize (runFrom traceProgram A tape s j).pc=pc
  fin_cases pc <;> simp [traceProgram,writesNatural,Fin.ext_iff] <;> omega

#print axioms trace_diagonal_index_bound
#print axioms trace_bounded_initialize
#print axioms trace_bounded_transition
#print axioms trace_bounded_runFrom
#print axioms trace_entry_all_naturals_bound
#print axioms trace_natural_frame
end SchurFormal.TraceSumVM
