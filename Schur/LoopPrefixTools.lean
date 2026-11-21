module
public import Schur.LoopPrefixBounds
public section
namespace SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem indexedLoopCost_constant (T i k : ℕ) :
    indexedLoopCost (fun _ => T) i k=T*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [indexedLoopCost,ih,Nat.mul_succ]
    omega

theorem prefix_naturals_append {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s mid : MachineState P) (first rest B : ℕ)
    (hRun : runFrom P A tape s first=mid)
    (hFirst : ∀ t,t ≤ first → ∀ r,(runFrom P A tape s t).naturals r ≤ B)
    (hRest : ∀ t,t ≤ rest → ∀ r,(runFrom P A tape mid t).naturals r ≤ B) :
    ∀ t,t ≤ first+rest → ∀ r,(runFrom P A tape s t).naturals r ≤ B := by
  intro t ht r
  by_cases hshort : t ≤ first
  · exact hFirst t hshort r
  · have htail : t-first ≤ rest := by omega
    have hSplit : runFrom P A tape s t=runFrom P A tape mid (t-first) := by
      calc
        _ = runFrom P A tape s (first+(t-first)) := by congr 1; omega
        _ = _ := by rw [runFrom_add,hRun]
    rw [hSplit]
    exact hRest (t-first) htail r
end SchurFormal.Operational
