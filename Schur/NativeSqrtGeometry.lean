module
public import Schur.IntegerSelectors
public import Schur.SamplerWordEntry
public section
namespace SchurFormal.NativeSqrt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def midpoint (lo hi : ℕ) : ℕ := (lo+hi)/2

@[expose] def Bracket (u lo hi : ℕ) : Prop :=
  lo^2 < u ∧ u ≤ hi^2 ∧ lo < hi

theorem midpoint_between (lo hi : ℕ) (h : lo+1 < hi) :
    lo < midpoint lo hi ∧ midpoint lo hi < hi := by
  unfold midpoint
  omega

@[expose] def bracketStep (u : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2-p.1 ≤ 1 then p
  else if (midpoint p.1 p.2)^2 < u then (midpoint p.1 p.2,p.2)
  else (p.1,midpoint p.1 p.2)

theorem bracketStep_valid (u lo hi : ℕ) (h : Bracket u lo hi) :
    Bracket u (bracketStep u (lo,hi)).1 (bracketStep u (lo,hi)).2 := by
  by_cases hs : hi-lo ≤ 1
  · simpa [bracketStep,hs] using h
  · have hmid := midpoint_between lo hi (by omega)
    by_cases hm : (midpoint lo hi)^2 < u
    · simpa [bracketStep,hs,hm,Bracket] using And.intro hm (And.intro h.2.1 hmid.2)
    · simpa [bracketStep,hs,hm,Bracket] using
        And.intro h.1 (And.intro (Nat.le_of_not_gt hm) hmid.1)

theorem bracketStep_shrink (u lo hi : ℕ) :
    (bracketStep u (lo,hi)).2-(bracketStep u (lo,hi)).1-1 ≤ (hi-lo-1)/2 := by
  by_cases hs : hi-lo ≤ 1
  · simp only [bracketStep,hs,ite_true,Prod.fst,Prod.snd]
    omega
  · by_cases hm : (midpoint lo hi)^2 < u
    · simp only [bracketStep,Prod.fst,Prod.snd,hs,ite_false,hm,ite_true]
      unfold midpoint
      omega
    · simp only [bracketStep,Prod.fst,Prod.snd,hs,ite_false,hm]
      unfold midpoint
      omega

theorem bracketStep_nested (u lo hi : ℕ) (h : lo < hi) :
    lo ≤ (bracketStep u (lo,hi)).1 ∧ (bracketStep u (lo,hi)).2 ≤ hi := by
  unfold bracketStep
  split
  · simp
  · have hmid := midpoint_between lo hi (by omega)
    split <;> simp <;> omega

@[expose] def brackets (u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,u+1)
  | k+1 => bracketStep u (brackets u k)

theorem initial_bracket (u : ℕ) (hu : 0 < u) : Bracket u 0 (u+1) := by
  unfold Bracket
  constructor
  · simpa using hu
  · constructor <;> nlinarith

theorem brackets_valid (u : ℕ) (hu : 0 < u) (k : ℕ) :
    Bracket u (brackets u k).1 (brackets u k).2 := by
  induction k with
  | zero => exact initial_bracket u hu
  | succ k ih => exact bracketStep_valid u _ _ ih

theorem brackets_width (u k : ℕ) :
    (brackets u k).2-(brackets u k).1-1 ≤ u/2^k := by
  induction k with
  | zero => simp [brackets]
  | succ k ih =>
    calc
      _ ≤ ((brackets u k).2-(brackets u k).1-1)/2 := bracketStep_shrink u _ _
      _ ≤ (u/2^k)/2 := Nat.div_le_div_right ih
      _ = u/2^(k+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]

theorem brackets_terminal (u : ℕ) (hu : 0 < u) :
    (brackets u (Nat.log2 u+1)).2-(brackets u (Nat.log2 u+1)).1 ≤ 1 := by
  have h := brackets_width u (Nat.log2 u+1)
  have hup : u < 2^(Nat.log2 u+1) := (SchurFormal.samplerWord_binade u hu).2
  rw [Nat.div_eq_of_lt hup] at h
  omega

theorem terminal_bracket_value (u lo hi : ℕ) (h : Bracket u lo hi)
    (hstop : hi-lo ≤ 1) : hi = SelectorVM.ceilingSqrt u := by
  rcases h with ⟨hlo,hhi,hlohi⟩
  have hroot := SelectorVM.ceilingSqrt_square u
  simp only [← pow_two] at hroot
  have hle : SelectorVM.ceilingSqrt u ≤ hi :=
    (SelectorVM.ceilingSqrt_le_iff u hi).mpr (by simpa only [pow_two] using hhi)
  have heq : hi = lo+1 := by omega
  by_contra hne
  have hsmall : SelectorVM.ceilingSqrt u ≤ lo := by omega
  have hsq : (SelectorVM.ceilingSqrt u)^2 ≤ lo^2 := by nlinarith
  omega

theorem terminal_brackets_value (u : ℕ) (hu : 0 < u) :
    (brackets u (Nat.log2 u+1)).2 = SelectorVM.ceilingSqrt u :=
  terminal_bracket_value u _ _ (brackets_valid u hu _) (brackets_terminal u hu)

end SchurFormal.NativeSqrt
