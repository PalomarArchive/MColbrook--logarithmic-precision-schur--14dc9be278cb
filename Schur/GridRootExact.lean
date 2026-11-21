module
public import Schur.ExactRepresentation
public section
namespace SchurFormal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem grid_root_offset (H:ℕ) (hH:1≤H):
    8*(2:ℝ)^(-(H:ℤ))*((2:ℝ)^(H-1))=4:=by
  have he:(-(H:ℤ))+((H-1:ℕ):ℤ)=-1:=by omega
  rw [mul_assoc,←zpow_natCast,←zpow_add₀ (by norm_num : (2:ℝ)≠0),he]
  norm_num

theorem roundBits_exact_root_endpoint (b H m:ℕ) (hb:2≤b) (hH:1≤H)
    (hsize:H+m+4≤b) (j:Fin (2^m)) (positive:Bool):
    let alpha:=8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)
    realValue (roundBits b (if positive then alpha+4 else alpha-4))=
      if positive then alpha+4 else alpha-4:=by
  let k:ℤ:=(2:ℤ)^(H-1)
  have hk:|k|≤(2:ℤ)^H:=by
    dsimp [k]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hval:8*(2:ℝ)^(-(H:ℤ))*(k:ℝ)=4:=by
    simpa only [k,Int.cast_pow,Int.cast_ofNat] using grid_root_offset H hH
  cases positive
  · have he:=roundBits_exact_gridCoordinate b H m hb hsize j (-k) (by simpa using hk)
    have harg:8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m+((-k:ℤ):ℝ))=
        8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)-4:=by
      push_cast
      rw [mul_add,mul_neg,hval]
      ring
    simpa only [Bool.false_eq_true,ite_false,harg] using he
  · have he:=roundBits_exact_gridCoordinate b H m hb hsize j k hk
    have harg:8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m+(k:ℝ))=
        8*(2:ℝ)^(-(H:ℤ))*((j.val:ℝ)/(2:ℝ)^m)+4:=by
      rw [mul_add,hval]
    simpa only [ite_true,harg] using he

#print axioms grid_root_offset
#print axioms roundBits_exact_root_endpoint
end SchurFormal
