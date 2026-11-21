module
public import Schur.TraceRank
public import Schur.StoredSign
public import Schur.ExecutionComposition
public section
namespace SchurFormal.TraceRankVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

@[expose] def rankProgram : Program where
  realRegisters:=11
  extraNaturals:=7
  extraLabels:=31
  literals:=5
  constants k:=match k.val with
    | 0=>1/2
    | 1=> -(1/2)
    | 2=>1
    | 3=>3
    | _=>0
  code pc:=match pc.val with
    | 0=>.literal 1 0 1
    | 1=>.literal 2 1 2
    | 2=>.literal 3 2 3
    | 3=>.literal 4 3 4
    | 4=>.literal 5 4 5
    | 5=>.natural 4 0 6
    | 6=>.natural 5 0 7
    | 7=>.natural 6 1 8
    | 8=>.natural 8 0 9
    | 9=>.naturalArithmetic .add 7 3 6 10
    | 10=>.less 0 2 30 11
    | 11=>.naturalLess 4 7 12 30
    | 12=>.castNatural 6 4 13
    | 13=>.arithmetic .add 7 6 1 14
    | 14=>.less 0 7 17 15
    | 15=>.naturalArithmetic .add 4 4 6 11
    | 17=>.arithmetic .sub 8 0 6 18
    | 18=>.less 8 5 19 20
    | 19=>.arithmetic .sub 9 5 8 21
    | 20=>.copy 9 8 21
    | 21=>.arithmetic .mul 10 4 9 22
    | 22=>.less 3 10 30 23
    | 23=>.naturalArithmetic .add 9 4 5 31
    | 30=>.natural 8 1 31
    | _=>.halt 0

instance : NeZero rankProgram.realRegisters := ⟨by decide⟩

theorem rank_integer_exact (b m k:ℕ) (hb:2 ≤ b)
    (hm:2*m+1<2^b) (hk:k ≤ m) :
    realValue (roundBits b (k:ℝ))=(k:ℝ) := by
  have hnum:(k:ℤ).natAbs<2^b := by simp only [Int.natAbs_natCast];omega
  exact roundBits_exact_integer b hb (k:ℤ) hnum

theorem rank_threshold_exact (b m k:ℕ) (hb:2 ≤ b)
    (hm:2*m+1<2^b) (hk:k ≤ m) :
    realValue (roundBits b ((k:ℝ)+1/2))=(k:ℝ)+1/2 := by
  have hnum:((2*k+1:ℕ):ℤ).natAbs<2^b := by
    simp only [Int.natAbs_natCast]
    omega
  have h:=roundBits_exact_dyadic b hb ((2*k+1:ℕ):ℤ) (-1) hnum
  have heq:(((2*k+1:ℕ):ℤ):ℝ)*(2:ℝ)^(-1:ℤ)=(k:ℝ)+1/2 := by
    norm_num
    ring
  rw [heq] at h
  exact h

@[expose] noncomputable def absFloat (b:ℕ) (x:BinaryFloat) : BinaryFloat :=
  if realValue x<0 then roundBits b (0-realValue x) else x

theorem absFloat_value (b:ℕ) (hb:2 ≤ b) (x:BinaryFloat) (hx:fitsPrecision b x) :
    realValue (absFloat b x)=|realValue x| := by
  by_cases hneg:realValue x<0
  · simp [absFloat,hneg,zero_sub,roundBits_neg_stored b hb x hx,abs_of_neg hneg]
  · simp [absFloat,hneg,abs_of_nonneg (le_of_not_gt hneg)]

@[expose] noncomputable def guardFloat (b:ℕ) (v:ℝ) (k:ℕ) : BinaryFloat :=
  roundBits b (3*realValue (absFloat b (roundBits b (v-(k:ℝ)))))

theorem guardFloat_value (b:ℕ) (hb:2 ≤ b) (v:ℝ) (k:ℕ) :
    realValue (guardFloat b v k)=TraceRank.roundedRankGuard b v k := by
  unfold guardFloat TraceRank.roundedRankGuard
  rw [absFloat_value b hb _ (roundBits_correct b hb _).1]

theorem rank_constants_exact (b:ℕ) (hb:2 ≤ b) (k:Fin 5) :
    realValue (roundBits b ((rankProgram.constants k:ℚ):ℝ))=
      ((rankProgram.constants k:ℚ):ℝ) := by
  have hpow:4 ≤ (2:ℕ)^b := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hb
  fin_cases k
  · simpa [rankProgram] using roundBits_exact_powerTwo b hb (-1)
  · simpa [rankProgram] using roundBits_exact_dyadic b hb (-1) (-1) (by norm_num;omega)
  · simpa [rankProgram] using roundBits_exact_integer b hb 1 (by norm_num;omega)
  · simpa [rankProgram] using roundBits_exact_integer b hb 3 (by norm_num;omega)
  · simp [rankProgram,roundBits,realValue,floatZero]

#print axioms rank_integer_exact
#print axioms rank_threshold_exact
#print axioms absFloat_value
#print axioms guardFloat_value
#print axioms rank_constants_exact
end SchurFormal.TraceRankVM
