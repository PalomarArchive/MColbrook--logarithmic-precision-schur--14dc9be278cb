module
public import Schur.ExactRepresentation
public section
namespace SchurFormal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem gridCoordinate_sum_dyadic (H m : ℕ) (j : Fin (2^m)) (k l : ℤ) :
    (8*(2 : ℝ)^(-(H : ℤ))*((j.val : ℝ)/(2 : ℝ)^m+(k : ℝ))) +
      (8*(2 : ℝ)^(-(H : ℤ))*((j.val : ℝ)/(2 : ℝ)^m+(l : ℝ))) =
    (((j.val+k*(2 : ℤ)^m)+(j.val+l*(2 : ℤ)^m) : ℤ) : ℝ)*
      (2 : ℝ)^(3-(H : ℤ)-(m : ℤ)) := by
  rw [gridCoordinate_dyadic,gridCoordinate_dyadic]
  push_cast
  ring

theorem roundBits_exact_grid_sum (b H m : ℕ) (hb : 2 ≤ b) (hsize : H+m+4 ≤ b)
    (j : Fin (2^m)) (k l : ℤ)
    (hk : |k| ≤ (2 : ℤ)^H) (hl : |l| ≤ (2 : ℤ)^H) :
    let x := 8*(2 : ℝ)^(-(H : ℤ))*((j.val : ℝ)/(2 : ℝ)^m+(k : ℝ))
    let y := 8*(2 : ℝ)^(-(H : ℤ))*((j.val : ℝ)/(2 : ℝ)^m+(l : ℝ))
    realValue (roundBits b (x+y)) = x+y := by
  dsimp only
  rw [gridCoordinate_sum_dyadic]
  apply roundBits_exact_dyadic b hb
  have hk' := gridCoefficient_bound H m j k hk
  have hl' := gridCoefficient_bound H m j l hl
  have hsum := Int.natAbs_add_le
    ((j.val : ℤ)+k*(2 : ℤ)^m) ((j.val : ℤ)+l*(2 : ℤ)^m)
  have hbound : (((j.val : ℤ)+k*(2 : ℤ)^m)+((j.val : ℤ)+l*(2 : ℤ)^m)).natAbs <
      2^(H+m+2) := by
    rw [show H+m+2 = (H+m+1)+1 by omega,pow_succ]
    omega
  exact hbound.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega))

theorem rounded_grid_midpoint_exact (b H m : ℕ) (hb : 2 ≤ b) (hsize : H+m+4 ≤ b)
    (j : Fin (2^m)) (k l : ℤ)
    (hk : |k| ≤ (2 : ℤ)^H) (hl : |l| ≤ (2 : ℤ)^H) :
    let x := 8*(2 : ℝ)^(-(H : ℤ))*((j.val : ℝ)/(2 : ℝ)^m+(k : ℝ))
    let y := 8*(2 : ℝ)^(-(H : ℤ))*((j.val : ℝ)/(2 : ℝ)^m+(l : ℝ))
    realValue (roundBits b (realValue (roundBits b (x+y))/2)) = (x+y)/2 := by
  dsimp only
  rw [roundBits_exact_half b hb _ (roundBits_correct b hb _).1]
  rw [roundBits_exact_grid_sum b H m hb hsize j k l hk hl]

end SchurFormal
