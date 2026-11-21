module
public import Schur.SubdivisionStructure
public import Schur.SplitMaskValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem maskedValue_idempotent {n : ℕ} (nodes : List BlockNode)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    maskedValue nodes (maskedValue nodes A)=maskedValue nodes A := by
  ext i j
  unfold maskedValue
  cases h : rowBlockStart nodes 0 i.val with
  | none => rfl
  | some start => by_cases hj : j.val < start <;> simp [hj]

theorem initialState_mask_fixed {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (alphaX alphaY : ℝ) (start used : ℕ) :
    maskedValue (initialState M0 alphaX alphaY start used).nodes
      (initialState M0 alphaX alphaY start used).S=
      (initialState M0 alphaX alphaY start used).S :=
  maskedValue_singleton ⟨n,CellSubdivision.rootCell alphaX alphaY⟩ M0

theorem levelValue_some_mask_fixed {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (s t : State n)
    (h : levelValue tape p horizontal s=some t) : maskedValue t.nodes t.S=t.S := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  obtain ⟨work,hw,Y,hY,Q,hQ,left,hleft,raw,hraw,hout⟩ := h
  subst t
  exact maskedValue_idempotent _ _

theorem iterateLevels_some_mask_fixed {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (fuel level : ℕ) (s t : State n)
    (hs : maskedValue s.nodes s.S=s.S)
    (h : iterateLevels tape p fuel level s=some t) : maskedValue t.nodes t.S=t.S := by
  induction fuel generalizing level s t with
  | zero =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact hs
  | succ fuel ih =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact hs
    · simp only [optionDo_some_iff] at h
      obtain ⟨next,hn,ht⟩ := h
      exact ih (level+1) next t (levelValue_some_mask_fixed tape p _ s next hn) ht
end SchurFormal.SubdivisionValue
