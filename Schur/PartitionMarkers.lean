module
public import Schur.PartitionMaskValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem rowBlockStart_mono (nodes : List BlockNode) (offset i j a b : ℕ)
    (hi : rowBlockStart nodes offset i=some a)
    (hj : rowBlockStart nodes offset j=some b) (hij : i ≤ j) : a ≤ b := by
  induction nodes generalizing offset with
  | nil => simp [rowBlockStart] at hi
  | cons node rest ih =>
    rw [rowBlockStart] at hi hj
    by_cases hI : offset ≤ i ∧ i < offset+node.order
    · rw [ite_eq_left hI] at hi
      have ha := Option.some.inj hi
      by_cases hJ : offset ≤ j ∧ j < offset+node.order
      · rw [ite_eq_left hJ] at hj
        have hb := Option.some.inj hj
        omega
      · rw [ite_eq_right hJ] at hj
        have hb := rowBlockStart_some_bounds rest (offset+node.order) j b hj
        omega
    · rw [ite_eq_right hI] at hi
      have hIb := rowBlockStart_some_bounds rest (offset+node.order) i a hi
      have hJ : ¬(offset ≤ j ∧ j < offset+node.order) := by omega
      rw [ite_eq_right hJ] at hj
      exact ih (offset+node.order) hi hj

theorem rowBlockStart_leader (nodes : List BlockNode) (offset i start : ℕ)
    (hi : rowBlockStart nodes offset i=some start) :
    rowBlockStart nodes offset start=some start := by
  induction nodes generalizing offset with
  | nil => simp [rowBlockStart] at hi
  | cons node rest ih =>
    rw [rowBlockStart] at hi
    by_cases hI : offset ≤ i ∧ i < offset+node.order
    · rw [ite_eq_left hI] at hi
      have he := Option.some.inj hi
      subst start
      rw [rowBlockStart,ite_eq_left (by omega)]
    · rw [ite_eq_right hI] at hi
      have hb := rowBlockStart_some_bounds rest (offset+node.order) i start hi
      rw [rowBlockStart,ite_eq_right (by omega)]
      exact ih (offset+node.order) hi

@[expose] def boundaryMarker (nodes : List BlockNode) (i : ℕ) : Bool :=
  decide (rowBlockStart nodes 0 i=some i)

@[expose] def scanLeader (markers : ℕ→Bool) : ℕ→ℕ
  | 0 => 0
  | k+1 => if markers k then k else scanLeader markers k

theorem scanLeader_last (markers : ℕ→Bool) (k start : ℕ)
    (hs : start < k) (hmark : markers start=true)
    (hmax : ∀ j,j < k → markers j=true → j ≤ start) : scanLeader markers k=start := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hm : markers k=true
    · have hk := hmax k (by omega) hm
      have he : start=k := by omega
      simp only [scanLeader,hm,ite_true,he]
    · have hne : start≠k := by intro he; subst start; exact hm hmark
      have hs' : start < k := by omega
      have hh := ih hs' (fun j hj hm => hmax j (by omega) hm)
      simp only [scanLeader,hm,Bool.false_eq_true,ite_false,hh]

theorem scanLeader_rowBlockStart (nodes : List BlockNode) (i start : ℕ)
    (h : rowBlockStart nodes 0 i=some start) :
    scanLeader (boundaryMarker nodes) (i+1)=start := by
  have hb := rowBlockStart_some_bounds nodes 0 i start h
  have hs := rowBlockStart_leader nodes 0 i start h
  apply scanLeader_last (boundaryMarker nodes) (i+1) start (by omega)
  · simpa only [boundaryMarker,decide_eq_true_eq] using hs
  · intro j hj hm
    have hj' : rowBlockStart nodes 0 j=some j := by
      simpa only [boundaryMarker,decide_eq_true_eq] using hm
    exact rowBlockStart_mono nodes 0 j i j start hj' h (by omega)
end SchurFormal.SubdivisionValue
