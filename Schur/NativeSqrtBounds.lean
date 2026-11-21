module
public import Schur.NativeSqrtEntry
public import Mathlib.Tactic

public section
namespace SchurFormal.NativeSqrt
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

structure SqrtBounded (s : MachineState sqrtProgram) (u M : ℕ) : Prop where
  naturals : ∀ r, s.naturals r ≤ M
  lower : s.naturals 4 ≤ u+1
  upper : s.naturals 5 ≤ u+1
  zero : s.naturals 8 = 0
  one : s.naturals 9 = 1
  two : s.naturals 10 = 2
  pc : 5 ≤ s.pc.val
  sum : s.pc = 8 → s.naturals 6 ≤ 2*(u+1)
  midpoint : 9 ≤ s.pc.val → s.pc.val ≤ 13 → s.naturals 6 ≤ u+1

theorem sqrtBounded_initialize (s : MachineState sqrtProgram) (u M : ℕ)
    (hM : ∀ r, s.naturals r ≤ M) (hb : (u+2)^2 ≤ M) :
    SqrtBounded (sqrtInitialize s u) u M := by
  simp only [pow_two] at hb
  constructor
  · intro r
    simp only [sqrtInitialize,Function.update_apply]
    split_ifs <;> first | exact hM _ | nlinarith
  all_goals simp [sqrtInitialize,sqrtProgram]

theorem sqrtBounded_transition {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u M : ℕ)
    (h : SqrtBounded s u M) (hb : (u+2)^2 ≤ M) :
    SqrtBounded (transition sqrtProgram A tape s) u M := by
  simp only [pow_two] at hb
  by_cases hs : s.status = .running
  · have hM := h.naturals
    have hlo := h.lower
    have hhi := h.upper
    have hz := h.zero
    have h1 := h.one
    have h2 := h.two
    have hdiff : s.naturals 5-s.naturals 4 ≤ u+1 := by omega
    have hbigU : u+1 ≤ M := by nlinarith
    have hpc := h.pc
    have hsum := h.sum
    have hmid := h.midpoint
    generalize heq : s.pc = pc
    have hpc' : 5 ≤ pc.val := by simpa [heq] using hpc
    have hsum' : pc = 8 → s.naturals 6 ≤ 2*(u+1) := by simpa [heq] using hsum
    have hmid' : 9 ≤ pc.val → pc.val ≤ 13 → s.naturals 6 ≤ u+1 := by
      simpa [heq] using hmid
    fin_cases pc <;> norm_num at hpc'
    all_goals try have hsum6 : s.naturals 6 ≤ 2*(u+1) := hsum' (by rfl)
    all_goals try have hdiv6 : s.naturals 6 / 2 ≤ u+1 := by omega
    all_goals try have hmid6 : s.naturals 6 ≤ u+1 := hmid' (by decide) (by decide)
    all_goals simp [transition,hs,heq,sqrtProgram,naturalOperation,hz,h1,h2]
    all_goals (try split_ifs) <;> constructor
    all_goals
      first
      | (intro r; simp [sqrtProgram,Function.update_apply]; (try split_ifs) <;>
          first | exact hM _ | omega | nlinarith)
      | (simp [sqrtProgram,Function.update_apply] <;> (try split_ifs) <;>
          first | omega | nlinarith)
  · cases hstatus : s.status <;> simp_all [transition]

theorem sqrtBounded_runFrom {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u M t : ℕ)
    (h : SqrtBounded s u M) (hb : (u+2)^2 ≤ M) :
    SqrtBounded (runFrom sqrtProgram A tape s t) u M := by
  induction t with
  | zero => exact h
  | succ t ih => exact sqrtBounded_transition A tape _ u M ih hb

theorem sqrt_entry_prefix_nat_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState sqrtProgram) (u M t : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hu : s.naturals 3=u)
    (hM : ∀ r, s.naturals r≤M) (hb : (u+2)^2≤M) :
    ∀ r, (runFrom sqrtProgram A tape s t).naturals r≤M := by
  by_cases ht : t<5
  · interval_cases t <;> intro r
    all_goals simp [runFrom,transition,sqrtProgram,hpc,hs,hu,naturalOperation,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | nlinarith)
  · have h5 : 5≤t := by omega
    have hrun : runFrom sqrtProgram A tape s t =
        runFrom sqrtProgram A tape (sqrtInitialize s u) (t-5) := by
      nth_rw 1 [show t=5+(t-5) by omega]
      rw [runFrom_add,sqrt_initialize_steps A tape s u hpc hs hu]
    rw [hrun]
    exact (sqrtBounded_runFrom A tape _ u M (t-5)
      (sqrtBounded_initialize s u M hM hb) hb).naturals

#print axioms sqrtBounded_initialize
#print axioms sqrtBounded_transition
#print axioms sqrtBounded_runFrom
#print axioms sqrt_entry_prefix_nat_bound
end SchurFormal.NativeSqrt
