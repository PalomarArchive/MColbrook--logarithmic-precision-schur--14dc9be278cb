module

public import Schur.FairBitEquivalences
public import Schur.ExecutionComposition
public import Schur.ExactRepresentation

public section
namespace SchurFormal.RandomWordVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def boolWord : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * boolWord bs

theorem boolWord_lt (bs : List Bool) : boolWord bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [boolWord]
  | cons b bs ih =>
    have hb := Bool.toNat_le b
    simp only [boolWord, List.length_cons, pow_succ]
    omega

theorem boolWord_append_bit (bs : List Bool) (b : Bool) :
    boolWord (bs ++ [b]) = boolWord bs + 2 ^ bs.length * b.toNat := by
  induction bs with
  | nil => simp [boolWord]
  | cons c bs ih =>
    simp only [List.cons_append, boolWord, ih, List.length_cons, pow_succ]
    ring

theorem bitVec_word_value (bs : List Bool) :
    (BitVec.ofBoolListLE bs).toNat = boolWord bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [BitVec.ofBoolListLE, BitVec.toNat_concat, ih, boolWord]
    omega

theorem wordOfBits_value {m : ℕ} (bits : FairBitTape m) :
    (wordOfBits bits).val = boolWord (List.ofFn bits) := by
  change ((BitVec.ofBoolListLE (List.ofFn bits)).cast _).toNat = _
  rw [BitVec.toNat_cast, bitVec_word_value]

@[expose] def tapeBit {cap : ℕ} (tape : FairBitTape cap) (j : ℕ) : Bool :=
  if h : j < cap then tape ⟨j, h⟩ else false

@[expose] def readWord {cap : ℕ} (tape : FairBitTape cap) (start k : ℕ) : ℕ :=
  boolWord (List.ofFn (fun i : Fin k => tapeBit tape (start + i.val)))

theorem readWord_zero {cap : ℕ} (tape : FairBitTape cap) (start : ℕ) :
    readWord tape start 0 = 0 := rfl

theorem readWord_succ {cap : ℕ} (tape : FairBitTape cap) (start k : ℕ) :
    readWord tape start (k + 1) =
      readWord tape start k + 2 ^ k * (tapeBit tape (start + k)).toNat := by
  simp only [readWord, List.ofFn_succ', List.concat_eq_append, boolWord_append_bit,
    List.length_ofFn, Fin.val_castSucc, Fin.val_last]

theorem readWord_lt {cap : ℕ} (tape : FairBitTape cap) (start k : ℕ) :
    readWord tape start k < 2 ^ k := by
  change boolWord (List.ofFn (fun i : Fin k => tapeBit tape (start + i.val))) < 2 ^ k
  simpa only [List.length_ofFn] using
    boolWord_lt (List.ofFn (fun i : Fin k => tapeBit tape (start + i.val)))

@[expose] def segmentTape {cap : ℕ} (tape : FairBitTape cap) (start m : ℕ) : FairBitTape m :=
  fun i => tapeBit tape (start + i.val)

theorem segment_word {cap : ℕ} (tape : FairBitTape cap) (start m : ℕ) :
    (wordOfBits (segmentTape tape start m)).val = readWord tape start m := by
  exact wordOfBits_value (segmentTape tape start m)

end SchurFormal.RandomWordVM
