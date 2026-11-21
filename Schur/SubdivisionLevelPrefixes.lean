module
public import Schur.SubdivisionStructure
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

inductive LevelPrefix {cap n : ℕ} (tape : FairBitTape cap) (c : Controls) (initial : State n) :
    ℕ→State n→Prop
  | initial : LevelPrefix tape c initial 0 initial
  | step {k : ℕ} {s next : State n}
      (previous : LevelPrefix tape c initial k s)
      (nonscalar : allScalar s.nodes=false)
      (execution : levelValue tape c (levelHorizontal k) s=some next) :
      LevelPrefix tape c initial (k+1) next

theorem iterateLevels_complete {cap n : ℕ} (tape : FairBitTape cap)
    (c : Controls) (initial : State n) (D : ℕ) (Inv : ℕ→State n→Prop)
    (hStep : ∀ k s,k < D → Inv k s → LevelPrefix tape c initial k s →
      allScalar s.nodes=false →
      ∃ next,levelValue tape c (levelHorizontal k) s=some next ∧ Inv (k+1) next)
    (hTerminal : ∀ s,Inv D s → allScalar s.nodes=true)
    (hInitial : Inv 0 initial) :
    ∃ k : ℕ,∃ final : State n,
      k ≤ D ∧ iterateLevels tape c D 0 initial=some final ∧
      Inv k final ∧ LevelPrefix tape c initial k final ∧ allScalar final.nodes=true := by
  have aux : ∀ fuel k s,k+fuel=D → Inv k s → LevelPrefix tape c initial k s →
      ∃ j : ℕ,∃ final : State n,j ≤ D ∧
        iterateLevels tape c fuel k s=some final ∧
        Inv j final ∧ LevelPrefix tape c initial j final ∧ allScalar final.nodes=true := by
    intro fuel
    induction fuel with
    | zero =>
      intro k s hsum hi hp
      have hk : k=D := by omega
      subst k
      have hall := hTerminal s hi
      exact ⟨D,s,le_rfl,by simp only [iterateLevels,hall,ite_true],hi,hp,hall⟩
    | succ fuel ih =>
      intro k s hsum hi hp
      cases hs : allScalar s.nodes with
      | true =>
        exact ⟨k,s,by omega,by simp only [iterateLevels,hs,ite_true],hi,hp,hs⟩
      | false =>
        obtain ⟨next,hnext,hInv⟩ := hStep k s (by omega) hi hp hs
        have hPrefix := LevelPrefix.step hp hs hnext
        obtain ⟨j,final,hj,hIter,hInvFinal,hPrefixFinal,hScalar⟩ :=
          ih (k+1) next (by omega) hInv hPrefix
        refine ⟨j,final,hj,?_,hInvFinal,hPrefixFinal,hScalar⟩
        simp only [iterateLevels,hs,Bool.false_eq_true,ite_false,optionDo_some_iff]
        exact ⟨next,hnext,hIter⟩
  exact aux D 0 initial (by omega) hInitial LevelPrefix.initial
end SchurFormal.SubdivisionValue
