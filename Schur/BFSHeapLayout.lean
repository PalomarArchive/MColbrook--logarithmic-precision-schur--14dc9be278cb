module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public section
namespace SchurFormal.BFSHeap

/-- Fixed regions used by the finite breadth-first controller. All lengths count
real BinaryFloat components, including both parts of every complex entry. -/
inductive Region where
  | exceptional | input | schur | basis | frame | adjoint | left | raw | newBasis
  | compact | localBasis | workspace | cells | markers | snapshot | scratch | output
  deriving DecidableEq

@[expose] def slot : Region→ℕ
  | .exceptional=>0 | .input=>1 | .schur=>2 | .basis=>3 | .frame=>4
  | .adjoint=>5 | .left=>6 | .raw=>7 | .newBasis=>8 | .compact=>9
  | .localBasis=>10 | .workspace=>11 | .cells=>12 | .markers=>13
  | .snapshot=>14 | .scratch=>15 | .output=>16

@[expose] def stride (n : ℕ) : ℕ := 2^20*(n+1)^2
@[expose] def base (n : ℕ) (r : Region) : ℕ := slot r*stride n
@[expose] def length (n : ℕ) : Region→ℕ
  | .exceptional | .output=>4*n*n
  | .workspace=>stride n
  | .cells=>4*n
  | .markers | .snapshot=>2*(n+1)
  | .scratch=>1
  | _=>2*n*n
@[expose] def capacity (n : ℕ) : ℕ := 17*stride n+1
@[expose] def Contains (n : ℕ) (r : Region) (a : ℕ) : Prop :=
  base n r≤a ∧ a<base n r+length n r

theorem slot_lt (r : Region) : slot r<17 := by cases r <;> decide

theorem slot_injective : Function.Injective slot := by
  intro r s h
  cases r <;> cases s <;> simp_all [slot]

theorem stride_pos (n : ℕ) : 0<stride n := by
  unfold stride
  positivity

theorem length_le_stride (n : ℕ) (r : Region) : length n r≤stride n := by
  have hsucc : n+1≤(n+1)^2 := by
    simpa only [Nat.mul_one,pow_two] using
      (Nat.mul_le_mul_left (n+1) (show 1≤n+1 by omega))
  have hn : n≤(n+1)^2 := (Nat.le_succ n).trans hsucc
  have hsq : n*n≤(n+1)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have h4 : 4*n*n≤stride n := by
    simpa only [stride,Nat.mul_assoc] using
      Nat.mul_le_mul (show 4≤2^20 by decide) hsq
  have h2 : 2*n*n≤stride n := by
    simpa only [stride,Nat.mul_assoc] using
      Nat.mul_le_mul (show 2≤2^20 by decide) hsq
  have hc : 4*n≤stride n := Nat.mul_le_mul (by decide) hn
  have hm : 2*(n+1)≤stride n := Nat.mul_le_mul (by decide) hsucc
  have h1 : 1≤stride n := by have := stride_pos n; omega
  cases r <;> simp only [length]
  all_goals first | exact h4 | exact h2 | exact hc | exact hm | exact h1 | exact le_rfl

theorem region_end_le_slot_end (n : ℕ) (r : Region) :
    base n r+length n r≤(slot r+1)*stride n := by
  have h := length_le_stride n r
  dsimp [base]
  nlinarith

theorem region_separated (n : ℕ) (r s : Region) (h : slot r<slot s) :
    base n r+length n r≤base n s := by
  refine (region_end_le_slot_end n r).trans ?_
  exact Nat.mul_le_mul_right (stride n) (by omega)

theorem region_end_lt_capacity (n : ℕ) (r : Region) :
    base n r+length n r<capacity n := by
  have h := region_end_le_slot_end n r
  have hs : slot r+1≤17 := by have := slot_lt r; omega
  have hm := Nat.mul_le_mul_right (stride n) hs
  unfold capacity
  omega

theorem regions_disjoint (n : ℕ) (r s : Region) (hrs : r≠s) (a : ℕ)
    (ha : Contains n r a) : ¬Contains n s a := by
  have hslot : slot r≠slot s := fun h=>hrs (slot_injective h)
  rcases lt_or_gt_of_ne hslot with h|h
  · have hs := region_separated n r s h
    unfold Contains at *
    omega
  · have hs := region_separated n s r h
    unfold Contains at *
    omega

theorem contains_lt_capacity (n : ℕ) (r : Region) (a : ℕ)
    (ha : Contains n r a) : a<capacity n :=
  ha.2.trans (region_end_lt_capacity n r)

theorem exceptional_base (n : ℕ) : base n .exceptional=0 := by simp [base,slot]

theorem exceptional_length (n : ℕ) : length n .exceptional=4*n*n := rfl

theorem output_fresh (n : ℕ) (r : Region) (hr : r≠.output) :
    base n r+length n r≤base n .output := by
  apply region_separated
  cases r <;> simp_all [slot]

theorem capacity_polynomial (n : ℕ) : capacity n≤2^25*(n+1)^2 := by
  have hp : 0<(n+1)^2 := by positivity
  dsimp [capacity,stride]
  norm_num
  omega

end SchurFormal.BFSHeap
