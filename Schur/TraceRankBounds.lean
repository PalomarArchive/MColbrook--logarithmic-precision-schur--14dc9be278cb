module
public import Schur.TraceRankExecution
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.TraceRankVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

structure RankBounded (s:MachineState rankProgram) (b M:ℕ) : Prop where
  naturals:∀r,s.naturals r ≤ M
  index:s.naturals 4 ≤ s.naturals 7
  capacity:s.naturals 3+2 ≤ M
  limit:s.naturals 7=s.naturals 3+1
  zero:s.naturals 5=0
  one:s.naturals 6=1
  precision:s.precision=some b
  pc:10 ≤ s.pc.val
  phase:12 ≤ s.pc.val → s.pc.val ≤ 23 → s.naturals 4<s.naturals 7

theorem rank_bounded_initialize (s:MachineState rankProgram) (b m M:ℕ)
    (hm:s.naturals 3=m) (hp:s.precision=some b)
    (hM:∀r,s.naturals r ≤ M) (hcap:m+2 ≤ M) :
    RankBounded (initialized b s) b M := by
  constructor
  · intro r
    simp only [initialized,nativeInitialized,constantsLoaded,Function.update_apply]
    split_ifs <;> first | exact hM _ | omega
  all_goals simp [initialized,nativeInitialized,constantsLoaded,rankProgram,hm,hp]
  all_goals omega

theorem rank_bounded_transition {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rankProgram) (b M:ℕ) (h:RankBounded s b M) :
    RankBounded (transition rankProgram A tape s) b M := by
  by_cases hs:s.status=.running
  · have hM:=h.naturals
    have hi:=h.index
    have hc:=h.capacity
    have hl:=h.limit
    have hz:=h.zero
    have h1:=h.one
    have hp:=h.precision
    have hpc:=h.pc
    have hphase:=h.phase
    generalize heq:s.pc=pc
    have hpc':10 ≤ pc.val := by simpa [heq] using hpc
    have hphase':12 ≤ pc.val → pc.val ≤ 23 → s.naturals 4<s.naturals 7 := by
      simpa [heq] using hphase
    fin_cases pc <;> norm_num at hpc'
    all_goals try have hlt:s.naturals 4<s.naturals 7:=hphase' (by decide) (by decide)
    all_goals simp [transition,rankProgram,hs,heq,hp,naturalOperation,hz,h1]
    all_goals (try split_ifs) <;> constructor
    all_goals
      first
      | (intro r;simp [rankProgram,Function.update_apply] <;> (try split_ifs) <;>
          first | exact hM _ | omega)
      | (simp [rankProgram,Function.update_apply] <;> (try split_ifs) <;> omega)
  · cases hstatus:s.status <;> simp_all [transition]

theorem rank_bounded_runFrom {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rankProgram) (b M k:ℕ) (h:RankBounded s b M) :
    RankBounded (runFrom rankProgram A tape s k) b M := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact rank_bounded_transition A tape _ b M ih

theorem rank_entry_all_naturals_bound {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rankProgram) (b m M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hM:∀r,s.naturals r ≤ M) (hcap:m+2 ≤ M) :
    ∀k,∀r,(runFrom rankProgram A tape s k).naturals r ≤ M := by
  intro k
  by_cases hk:k<10
  · interval_cases k <;> intro r
    all_goals simp [runFrom,transition,rankProgram,hpc,hs,hp,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | omega)
  · have hrun:runFrom rankProgram A tape s k=
        runFrom rankProgram A tape (initialized b s) (k-10) := by
      nth_rw 1 [show k=10+(k-10) by omega]
      rw [runFrom_add,initialize_steps A tape s b hpc hs hp]
    rw [hrun]
    exact (rank_bounded_runFrom A tape _ b M (k-10)
      (rank_bounded_initialize s b m M hm hp hM hcap)).naturals

theorem rankProgram_scalar (pc:Fin (rankProgram.extraLabels+1)) :
    ScalarOnly (rankProgram.code pc) := by
  simp only [rankProgram]
  split <;> trivial

theorem rank_metadata {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rankProgram) (k:ℕ) :
    (runFrom rankProgram A tape s k).memory=s.memory ∧
      (runFrom rankProgram A tape s k).precision=s.precision ∧
      (runFrom rankProgram A tape s k).usedBits=s.usedBits :=
  runFrom_scalar_metadata A tape s k (fun _ _=>rankProgram_scalar _)

theorem rank_natural_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState rankProgram) (k:ℕ) (r:Fin 10) (hr:r.val<4) :
    (runFrom rankProgram A tape s k).naturals r=s.naturals r := by
  apply runFrom_natural_frame
  intro j hj
  generalize (runFrom rankProgram A tape s j).pc=pc
  fin_cases pc <;> simp [rankProgram,writesNatural,Fin.ext_iff] <;> omega

theorem rank_entry_return_active {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState rankProgram)
    (b m:ℕ) (v:ℝ) (hb:2 ≤ b) (hm:2*m+1<2^b)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (horder:s.naturals 3=m) (hv:realValue (s.reals 0)=v) :
    ∃steps,steps ≤ 5*m+26 ∧
      (runFrom rankProgram A tape s steps).pc=31 ∧
      (runFrom rankProgram A tape s steps).status=.running ∧
      rankResult (runFrom rankProgram A tape s steps)=TraceRank.traceRank b m v ∧
      (runFrom rankProgram A tape s steps).naturals 8 ≤ 1 ∧
      (runFrom rankProgram A tape s steps).memory=s.memory ∧
      (runFrom rankProgram A tape s steps).precision=s.precision ∧
      (runFrom rankProgram A tape s steps).usedBits=s.usedBits ∧
      (∀j,j<steps → (runFrom rankProgram A tape s j).pc≠31) := by
  obtain ⟨steps,hsteps,hret,hstatus,hvalue,hflag⟩:=rank_entry_return A tape s b m v hb hm hpc hs hp horder hv
  have hmeta:=rank_metadata A tape s steps
  exact ⟨steps,hsteps,hret,hstatus,hvalue,hflag,hmeta.1,hmeta.2.1,hmeta.2.2,
    runFrom_prefix_avoids_halt A tape s steps hstatus 31 0 rfl⟩

#print axioms rank_bounded_initialize
#print axioms rank_bounded_transition
#print axioms rank_bounded_runFrom
#print axioms rank_entry_all_naturals_bound
#print axioms rankProgram_scalar
#print axioms rank_metadata
#print axioms rank_natural_frame
#print axioms rank_entry_return_active
end SchurFormal.TraceRankVM
