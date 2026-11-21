module
public import Schur.SamplerWordEntry
public import Schur.RandomWordLoop
public section
namespace SchurFormal
set_option backward.isDefEq.respectTransparency false
open RandomWordVM

@[expose] noncomputable def optionMatrix {m r : ℕ}
    (entries : Matrix (Fin m) (Fin r) (Option ℂ)) :
    Option (Matrix (Fin m) (Fin r) ℂ) :=
  if h : ∀ i j, (entries i j).isSome=true then
    some (fun i j => (entries i j).get (h i j))
  else none

theorem optionMatrix_some_iff {m r : ℕ}
    (entries : Matrix (Fin m) (Fin r) (Option ℂ)) (A : Matrix (Fin m) (Fin r) ℂ) :
    optionMatrix entries=some A ↔ ∀ i j, entries i j=some (A i j) := by
  classical
  constructor
  · intro hres
    unfold optionMatrix at hres
    split_ifs at hres with h
    · have heq := Option.some.inj hres
      subst A
      intro i j
      exact (Option.some_get (h i j)).symm
  · intro hall
    have h : ∀ i j, (entries i j).isSome=true := by
      intro i j
      rw [hall i j]
      rfl
    unfold optionMatrix
    rw [dif_pos h]
    congr 1
    ext i j
    simp only [hall,Option.get_some]

@[expose] noncomputable def samplerMatrixEntries {cap : ℕ}
    (tape : FairBitTape cap) (start b J ell width m r : ℕ) :
    Matrix (Fin m) (Fin r) (Option ℂ) := fun i j =>
  let offset := start+2*width*(i.val*r+j.val)
  samplerWordEntry b J ell width (readWord tape offset width) (readWord tape (offset+width) width)

@[expose] noncomputable def samplerMatrixAt {cap : ℕ}
    (tape : FairBitTape cap) (start used entryCap b J ell width m r : ℕ) :
    Option (Matrix (Fin m) (Fin r) ℂ × ℕ × ℕ) :=
  if used+m*r≤entryCap then
    (optionMatrix (samplerMatrixEntries tape start b J ell width m r)).map
      (fun A => (A,start+2*width*(m*r),used+m*r))
  else none

theorem samplerMatrixAt_some_iff {cap : ℕ} (tape : FairBitTape cap)
    (start used entryCap b J ell width m r : ℕ)
    (A : Matrix (Fin m) (Fin r) ℂ) (nextBit nextEntry : ℕ) :
    samplerMatrixAt tape start used entryCap b J ell width m r = some (A,nextBit,nextEntry) ↔
      used+m*r≤entryCap ∧
      nextBit=start+2*width*(m*r) ∧ nextEntry=used+m*r ∧
      (∀ i j, samplerMatrixEntries tape start b J ell width m r i j=some (A i j)) := by
  classical
  unfold samplerMatrixAt
  split_ifs with h
  · simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨B,hB,hout⟩
      have hA : B=A := congrArg Prod.fst hout
      have hnB : start+2*width*(m*r)=nextBit := congrArg (fun x => x.2.1) hout
      have hnE : used+m*r=nextEntry := congrArg (fun x => x.2.2) hout
      subst B
      exact ⟨h,hnB.symm,hnE.symm,(optionMatrix_some_iff _ A).mp hB⟩
    · rintro ⟨_,hnB,hnE,hA⟩
      exact ⟨A,(optionMatrix_some_iff _ A).mpr hA,by rw [hnB,hnE]⟩
  · constructor
    · simp
    · rintro ⟨he,_⟩
      exact False.elim (h he)


theorem samplerMatrix_entry_read_bound (start width m r : ℕ) (i : Fin m) (j : Fin r) :
    start+2*width*(i.val*r+j.val)+width+width ≤ start+2*width*(m*r) := by
  have hi := Nat.mul_le_mul_right r (Nat.succ_le_of_lt i.isLt)
  have hindex : i.val*r+j.val+1 ≤ m*r := by nlinarith [j.isLt]
  have hmul := Nat.mul_le_mul_left (2*width) hindex
  nlinarith

theorem samplerMatrixAt_success_bounds {cap : ℕ} (tape : FairBitTape cap)
    (start used entryCap b J ell width m r : ℕ)
    (A : Matrix (Fin m) (Fin r) ℂ) (nextBit nextEntry : ℕ)
    (h : samplerMatrixAt tape start used entryCap b J ell width m r = some (A,nextBit,nextEntry)) :
    nextEntry≤entryCap ∧ used≤nextEntry ∧ start≤nextBit ∧
      (∀ i : Fin m, ∀ j : Fin r,
        start+2*width*(i.val*r+j.val)+width+width≤nextBit) := by
  obtain ⟨hc,hb,he,hentries⟩ := (samplerMatrixAt_some_iff tape start used entryCap
    b J ell width m r A nextBit nextEntry).mp h
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i j
  rw [hb]
  exact samplerMatrix_entry_read_bound start width m r i j

end SchurFormal
