module
public import Schur.MatrixMagnitudeProgram
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.MagnitudeScanVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

structure ScanBounded (s : MachineState scanProgram) (M : ℕ) : Prop where
  naturals:∀r,s.naturals r ≤ M
  index:s.naturals 5 ≤ s.naturals 3
  capacity:s.naturals 4+s.naturals 3+1 ≤ M
  zero:s.naturals 6=0
  one:s.naturals 7=1
  pc:4 ≤ s.pc.val
  phase:5 ≤ s.pc.val → s.pc.val ≤ 9 → s.naturals 5<s.naturals 3

theorem bounded_initialize (s:MachineState scanProgram) (count base M:ℕ)
    (hc:s.naturals 3=count) (hb:s.naturals 4=base)
    (hM:∀r,s.naturals r ≤ M) (hcap:base+count+1 ≤ M) :
    ScanBounded (initialized s) M := by
  constructor
  · intro r
    simp only [initialized,Function.update_apply]
    split_ifs <;> first | exact hM _ | omega
  all_goals simp [initialized,scanProgram,hc,hb]
  omega

theorem bounded_transition {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (M:ℕ) (h:ScanBounded s M) :
    ScanBounded (transition scanProgram A tape s) M := by
  by_cases hs:s.status=.running
  · have hM:=h.naturals
    have hi:=h.index
    have hc:=h.capacity
    have hz:=h.zero
    have h1:=h.one
    have hp:=h.pc
    have hphase:=h.phase
    generalize heq:s.pc=pc
    have hp':4 ≤ pc.val := by simpa [heq] using hp
    have hphase':5 ≤ pc.val → pc.val ≤ 9 → s.naturals 5<s.naturals 3 := by
      simpa [heq] using hphase
    fin_cases pc <;> norm_num at hp'
    all_goals try have hlt:s.naturals 5<s.naturals 3:=hphase' (by decide) (by decide)
    all_goals simp [transition,scanProgram,hs,heq,naturalOperation,hz,h1]
    all_goals (try split_ifs) <;> constructor
    all_goals
      first
      | (intro r;simp [scanProgram,Function.update_apply] <;> (try split_ifs) <;>
          first | exact hM _ | omega)
      | (simp [scanProgram,Function.update_apply] <;> (try split_ifs) <;> omega)
  · cases hstatus:s.status <;> simp_all [transition]

theorem bounded_runFrom {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (M k:ℕ) (h:ScanBounded s M) :
    ScanBounded (runFrom scanProgram A tape s k) M := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact bounded_transition A tape _ M ih

theorem scan_entry_all_naturals_bound {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (count base M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running)
    (hc:s.naturals 3=count) (hb:s.naturals 4=base)
    (hM:∀r,s.naturals r ≤ M) (hcap:base+count+1 ≤ M) :
    ∀k,∀r,(runFrom scanProgram A tape s k).naturals r ≤ M := by
  intro k
  by_cases hk:k<4
  · interval_cases k <;> intro r
    all_goals simp [runFrom,transition,scanProgram,hpc,hs,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | omega)
  · have h4:4 ≤ k:=by omega
    have hrun:runFrom scanProgram A tape s k=
        runFrom scanProgram A tape (initialized s) (k-4) := by
      nth_rw 1 [show k=4+(k-4) by omega]
      rw [runFrom_add,initialize_steps A tape s hpc hs]
    rw [hrun]
    exact (bounded_runFrom A tape _ M (k-4) (bounded_initialize s count base M hc hb hM hcap)).naturals

theorem scan_scalar (pc:Fin (scanProgram.extraLabels+1)) : ScalarOnly (scanProgram.code pc) := by
  simp only [scanProgram]
  split <;> trivial

theorem scan_metadata {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (k:ℕ) :
    (runFrom scanProgram A tape s k).memory=s.memory ∧
      (runFrom scanProgram A tape s k).precision=s.precision ∧
      (runFrom scanProgram A tape s k).usedBits=s.usedBits :=
  runFrom_scalar_metadata A tape s k (fun _ _=>scan_scalar _)

theorem scan_real_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (k:ℕ) (r:Fin scanProgram.realRegisters) (hr:r≠2) :
    (runFrom scanProgram A tape s k).reals r=s.reals r := by
  apply runFrom_real_frame
  intro j hj
  generalize (runFrom scanProgram A tape s j).pc=pc
  fin_cases pc <;> simp [scanProgram,writesReal,hr,ne_comm]

theorem scan_natural_frame {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState scanProgram) (k:ℕ) (r:Fin (scanProgram.extraNaturals+3)) (hr:r.val<5) :
    (runFrom scanProgram A tape s k).naturals r=s.naturals r := by
  apply runFrom_natural_frame
  intro j hj
  generalize (runFrom scanProgram A tape s j).pc=pc
  fin_cases pc <;> simp [scanProgram,writesNatural,Fin.ext_iff] <;> omega

#print axioms bounded_initialize
#print axioms bounded_transition
#print axioms bounded_runFrom
#print axioms scan_entry_all_naturals_bound
#print axioms scan_scalar
#print axioms scan_metadata
#print axioms scan_real_frame
#print axioms scan_natural_frame
end SchurFormal.MagnitudeScanVM
