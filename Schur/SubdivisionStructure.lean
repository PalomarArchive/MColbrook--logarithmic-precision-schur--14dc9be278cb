module
public import Schur.SubdivisionAlgorithm
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

universe u

theorem optionDo_some_iff {α β : Type u} (x : Option α) (f : α → Option β) (y : β) :
    (do let a ← x
        f a) = some y ↔ ∃ a, x=some a ∧ f a=some y := by
  cases x <;> simp

theorem levelValue_some_masked {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (s t : State n) (h : levelValue tape p horizontal s=some t) :
    ∃ raw : Matrix (Fin n) (Fin n) ℂ, t.S=maskedValue t.nodes raw := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  rcases h with ⟨work,hw,Y,hY,Q,hQ,left,hleft,raw,hraw,hout⟩
  subst t
  exact ⟨raw,rfl⟩

theorem iterateLevels_some_allScalar {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (fuel level : ℕ) (s t : State n) (h : iterateLevels tape p fuel level s=some t) :
    allScalar t.nodes=true := by
  induction fuel generalizing level s t with
  | zero =>
    rw [iterateLevels] at h
    split_ifs at h with hall
    · have he := Option.some.inj h
      subst t
      exact hall
  | succ fuel ih =>
    rw [iterateLevels] at h
    split_ifs at h with hall
    · have he := Option.some.inj h
      subst t
      exact hall
    · simp only [optionDo_some_iff] at h
      obtain ⟨next,hn,ht⟩ := h
      exact ih (level+1) next t ht

@[expose] def TerminalShape {n : ℕ} (s : State n) : Prop :=
  allScalar s.nodes=true → ∀ i j : Fin n, j.val < i.val → s.S i j=0

theorem levelValue_terminalShape {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (s t : State n) (h : levelValue tape p horizontal s=some t) :
    TerminalShape t := by
  obtain ⟨raw,hr⟩ := levelValue_some_masked tape p horizontal s t h
  intro hall i j hji
  rw [hr]
  exact maskedValue_upperTriangular t.nodes raw hall i j hji

theorem iterateLevels_terminalShape {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (fuel level : ℕ) (s t : State n) (hs : TerminalShape s)
    (h : iterateLevels tape p fuel level s=some t) : TerminalShape t := by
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
      exact ih (level+1) next t (levelValue_terminalShape tape p _ s next hn) ht

theorem initialState_terminalShape {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (alphaX alphaY : ℝ) (start used : ℕ) :
    TerminalShape (initialState M0 alphaX alphaY start used) := by
  intro hall i j hji
  have hnode := ((allScalar_iff _).mp hall)
    ⟨n,CellSubdivision.rootCell alphaX alphaY⟩ (by simp [initialState])
  change n=1 at hnode
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem runSubdivision_some_upperTriangular {cap n : ℕ}
    (tape : FairBitTape cap) (p : Controls) (D : ℕ)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (alphaX alphaY : ℝ) (start used : ℕ)
    (t : State n) (h : runSubdivision tape p D M0 alphaX alphaY start used=some t) :
    ∀ i j : Fin n, j.val < i.val → t.S i j=0 := by
  have hall := iterateLevels_some_allScalar tape p D 0 _ t h
  have hshape := iterateLevels_terminalShape tape p D 0 _ t
    (initialState_terminalShape M0 alphaX alphaY start used) h
  exact hshape hall
end SchurFormal.SubdivisionValue
