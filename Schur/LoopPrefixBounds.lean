module
public import Schur.ExecutionComposition
public section
namespace SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

@[expose] def indexedLoop {P : Program} (next : MachineState P→ℕ→MachineState P)
    (s : MachineState P) (i : ℕ) : ℕ→MachineState P
  | 0 => s
  | k+1 => indexedLoop next (next s i) (i+1) k

@[expose] def indexedLoopCost (cost : ℕ→ℕ) (i : ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => cost i+indexedLoopCost cost (i+1) k

theorem indexedLoop_run {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (next : MachineState P→ℕ→MachineState P) (cost : ℕ→ℕ)
    (Ready : ℕ→MachineState P→Prop) (bound : ℕ)
    (hStep : ∀ i s,i < bound → Ready i s →
      runFrom P A tape s (cost i)=next s i)
    (hReady : ∀ i s,i < bound → Ready i s → Ready (i+1) (next s i))
    (s : MachineState P) (i k : ℕ) (hi : i+k ≤ bound) (hs : Ready i s) :
    runFrom P A tape s (indexedLoopCost cost i k)=indexedLoop next s i k := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    rw [indexedLoopCost,runFrom_add,hStep i s (by omega) hs]
    exact ih (next s i) (i+1) (by omega) (hReady i s (by omega) hs)

theorem indexedLoop_naturals {P : Program}
    (next : MachineState P→ℕ→MachineState P)
    (Ready : ℕ→MachineState P→Prop) (bound M : ℕ)
    (hReady : ∀ i s,i < bound → Ready i s → Ready (i+1) (next s i))
    (hReset : ∀ i s,i < bound → Ready i s → (∀ r,s.naturals r ≤ M) →
      ∀ r,(next s i).naturals r ≤ M)
    (s : MachineState P) (i k : ℕ) (hi : i+k ≤ bound) (hs : Ready i s)
    (hNat : ∀ r,s.naturals r ≤ M) :
    ∀ r,(indexedLoop next s i k).naturals r ≤ M := by
  induction k generalizing s i with
  | zero => exact hNat
  | succ k ih =>
    exact ih (next s i) (i+1) (by omega) (hReady i s (by omega) hs)
      (hReset i s (by omega) hs hNat)

theorem indexedLoop_prefix_naturals {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (next : MachineState P→ℕ→MachineState P) (cost : ℕ→ℕ)
    (Ready : ℕ→MachineState P→Prop) (bound M B : ℕ)
    (hMB : M ≤ B)
    (hStep : ∀ i s,i < bound → Ready i s →
      runFrom P A tape s (cost i)=next s i)
    (hReady : ∀ i s,i < bound → Ready i s → Ready (i+1) (next s i))
    (hReset : ∀ i s,i < bound → Ready i s → (∀ r,s.naturals r ≤ M) →
      ∀ r,(next s i).naturals r ≤ M)
    (hPhase : ∀ i s,i < bound → Ready i s → (∀ r,s.naturals r ≤ M) →
      ∀ t,t ≤ cost i → ∀ r,(runFrom P A tape s t).naturals r ≤ B)
    (s : MachineState P) (i k : ℕ) (hi : i+k ≤ bound) (hs : Ready i s)
    (hNat : ∀ r,s.naturals r ≤ M) :
    ∀ t,t ≤ indexedLoopCost cost i k → ∀ r,(runFrom P A tape s t).naturals r ≤ B := by
  induction k generalizing s i with
  | zero =>
    intro t ht r
    have he : t=0 := by simpa only [indexedLoopCost] using Nat.eq_zero_of_le_zero ht
    rw [he]
    exact (hNat r).trans hMB
  | succ k ih =>
    intro t ht r
    have hi0 : i < bound := by omega
    by_cases hshort : t ≤ cost i
    · exact hPhase i s hi0 hs hNat t hshort r
    · have hNextReady := hReady i s hi0 hs
      have hNextNat := hReset i s hi0 hs hNat
      have htail : t-cost i ≤ indexedLoopCost cost (i+1) k := by
        change t ≤ cost i+indexedLoopCost cost (i+1) k at ht
        omega
      have hRec := ih (next s i) (i+1) (by omega) hNextReady hNextNat (t-cost i) htail r
      have hSplit : runFrom P A tape s t=runFrom P A tape (next s i) (t-cost i) := by
        calc
          _ = runFrom P A tape s (cost i+(t-cost i)) := by congr 1; omega
          _ = _ := by rw [runFrom_add,hStep i s hi0 hs]
      rw [hSplit]
      exact hRec
end SchurFormal.Operational

namespace SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

/-- Variable-time calls compose through a uniform prefix cap and a reset at
their boundaries. The time witnesses belong to the proof, not the machine. -/
theorem indexedLoop_bounded_execution {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (next : MachineState P→ℕ→MachineState P) (budget : ℕ→ℕ)
    (Ready : ℕ→MachineState P→Prop) (bound M B : ℕ) (hMB : M ≤ B)
    (hReady : ∀ i s,i < bound → Ready i s → Ready (i+1) (next s i))
    (hReset : ∀ i s,i < bound → Ready i s → (∀ r,s.naturals r ≤ M) →
      ∀ r,(next s i).naturals r ≤ M)
    (hStep : ∀ i s,i < bound → Ready i s → (∀ r,s.naturals r ≤ M) →
      ∃ t,t ≤ budget i ∧ runFrom P A tape s t=next s i ∧
        ∀ u,u ≤ t → ∀ r,(runFrom P A tape s u).naturals r ≤ B)
    (s : MachineState P) (i k : ℕ) (hi : i+k ≤ bound) (hs : Ready i s)
    (hNat : ∀ r,s.naturals r ≤ M) :
    ∃ t,t ≤ indexedLoopCost budget i k ∧
      runFrom P A tape s t=indexedLoop next s i k ∧
      ∀ u,u ≤ t → ∀ r,(runFrom P A tape s u).naturals r ≤ B := by
  induction k generalizing s i with
  | zero =>
    refine ⟨0,le_rfl,rfl,?_⟩
    intro u hu r
    have he : u=0 := by omega
    rw [he]
    exact (hNat r).trans hMB
  | succ k ih =>
    have hi0 : i < bound := by omega
    obtain ⟨t1,h1,hRun1,hPrefix1⟩ := hStep i s hi0 hs hNat
    obtain ⟨t2,h2,hRun2,hPrefix2⟩ := ih (next s i) (i+1) (by omega)
      (hReady i s hi0 hs) (hReset i s hi0 hs hNat)
    refine ⟨t1+t2,?_,?_,?_⟩
    · change t1+t2 ≤ budget i+indexedLoopCost budget (i+1) k
      omega
    · rw [runFrom_add,hRun1,hRun2]
      rfl
    · intro u hu r
      by_cases hshort : u ≤ t1
      · exact hPrefix1 u hshort r
      · have hTail : u-t1 ≤ t2 := by omega
        have hSplit : runFrom P A tape s u=runFrom P A tape (next s i) (u-t1) := by
          calc
            _ = runFrom P A tape s (t1+(u-t1)) := by congr 1; omega
            _ = _ := by rw [runFrom_add,hRun1]
        rw [hSplit]
        exact hPrefix2 (u-t1) hTail r
end SchurFormal.Operational
