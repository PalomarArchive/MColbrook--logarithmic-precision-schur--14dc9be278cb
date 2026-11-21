module
public import Schur.MatrixMultiplyStorage
public section
namespace SchurFormal.AdjointVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
@[expose] def transposeIndex (m k : ℕ) : ℕ:=m*(k%m)+k/m
theorem transposeIndex_pair {m i j : ℕ} (hi:i<m) (hj:j<m) :
    transposeIndex m (m*i+j)=m*j+i := by
  have hm:0<m:=by omega
  simp [transposeIndex,Nat.mul_add_div hm i j,Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
theorem quotient_lt_order {m k : ℕ} (hk:k<m*m) : k/m<m := by
  have hm:0<m:=by
    by_contra h
    have h0:m=0:=by omega
    simp [h0] at hk
  exact (Nat.div_lt_iff_lt_mul hm).2 hk
theorem transposeIndex_lt {m k : ℕ} (hk:k<m*m) : transposeIndex m k<m*m := by
  have hm:0<m:=by
    by_contra h
    have h0:m=0:=by omega
    simp [h0] at hk
  exact MultiplyVM.flatIndex_lt (Nat.mod_lt k hm) (quotient_lt_order hk)
theorem transposeIndex_injective {m k l : ℕ}
    (hk:k<m*m) (hl:l<m*m) (he:transposeIndex m k=transposeIndex m l) : k=l := by
  obtain ⟨hmod,hdiv⟩:=MultiplyVM.flatIndex_injective
    (quotient_lt_order hk) (quotient_lt_order hl) he
  have hkId:=Nat.mod_add_div k m
  have hlId:=Nat.mod_add_div l m
  rw [hmod,hdiv] at hkId
  omega
theorem transpose_component_injective {m target k l e f : ℕ}
    (hk:k<m*m) (hl:l<m*m) (he:e<2) (hf:f<2)
    (heq:target+2*transposeIndex m k+e=target+2*transposeIndex m l+f) :
    k=l ∧ e=f := by
  have ht:transposeIndex m k=transposeIndex m l:=by omega
  exact ⟨transposeIndex_injective hk hl ht,by omega⟩
end SchurFormal.AdjointVM
