module

public import Schur.QRRectangularCore
public import Mathlib.Tactic

/-! Full rectangular QR by literal zero padding and one square Householder call.
No rank hypothesis is needed, including for zero and dependent columns. -/

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

@[expose] def qrPadToSquare {m r : ℕ} (hr : r ≤ m)
    (Y : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if h : j.val < r then Y i ⟨j.val, h⟩ else 0

@[expose] noncomputable def qrRectangularQ (b : ℕ) {m r : ℕ} (hr : r ≤ m)
    (Y : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  qrHouseholderQ b (qrPadToSquare hr Y)

@[expose] noncomputable def qrRectangularR (b : ℕ) {m r : ℕ} (hr : r ≤ m)
    (Y : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin m) (Fin r) ℂ :=
  fun i j => qrHouseholderR b (qrPadToSquare hr Y) i (Fin.castLE hr j)

@[expose] def qrThinColumns {m r : ℕ} (hr : r ≤ m)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin r) ℂ :=
  fun i j => Z i (Fin.castLE hr j)

theorem qrPadToSquare_eq_padRight (r s : ℕ) (hr : r ≤ r + s)
    (Y : Matrix (Fin (r + s)) (Fin r) ℂ) :
    qrPadToSquare hr Y = qrPadRight s Y := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [qrPadToSquare, qrPadRight]
  · have h : ¬ (Fin.natAdd r k).val < r := by change ¬ r + k.val < r; omega
    simp [qrPadToSquare, qrPadRight]

theorem qrThinColumns_eq_firstColumns (r s : ℕ) (hr : r ≤ r + s)
    (Z : Matrix (Fin (r + s)) (Fin (r + s)) ℂ) :
    qrThinColumns hr Z = qrFirstColumns r s Z := rfl

theorem qrThinColumns_gram {m r : ℕ} (hr : r ≤ m)
    (Z : Matrix (Fin m) (Fin m) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    (qrThinColumns hr Z).conjTranspose * qrThinColumns hr Z = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hZ
  ext i j
  have he := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ =>
    A (Fin.castLE hr i) (Fin.castLE hr j)) h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
    qrThinColumns, Matrix.one_apply, Fin.ext_iff] using he

theorem qrRectangular_kernel_C0_append (b : ℕ) (hb : 2 ≤ b) (r s : ℕ)
    (hm : 1 ≤ r + s) (Y : Matrix (Fin (r + s)) (Fin r) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * ((r + s : ℕ) : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    ∃ Z : Matrix (Fin (r + s)) (Fin (r + s)) ℂ,
      ∃ Δ : Matrix (Fin (r + s)) (Fin r) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin (r + s)) ℂ ∧
      Y + Δ = Z * qrFirstColumns r s (qrHouseholderR b (qrPadRight s Y)) ∧
      spectralNorm (qrHouseholderQ b (qrPadRight s Y) - Z) ≤
        (2 : ℝ) ^ 20 * ((r + s : ℕ) : ℝ) ^ 6 * roundingUnit b ∧
      qrRectangularNorm Δ ≤
        (2 : ℝ) ^ 20 * ((r + s : ℕ) : ℝ) ^ 6 * roundingUnit b * qrRectangularNorm Y ∧
      (∀ i : Fin (r + s), ∀ j : Fin r, j.val < i.val →
        qrFirstColumns r s (qrHouseholderR b (qrPadRight s Y)) i j = 0) := by
  rcases qrHouseholder_kernel_C0 b hb hm (qrPadRight s Y) hkernel with
    ⟨Z, D, hZ, hf, hQ, hD, htri⟩
  refine ⟨Z, qrFirstColumns r s D, hZ, ?_, hQ, ?_, ?_⟩
  · have he := congrArg (qrFirstColumns r s) hf
    simpa only [qrFirstColumns_add, qrFirstColumns_mul, qrFirstColumns_pad] using he
  · exact (qrFirstColumns_norm_le r s D).trans (by
      simpa only [qrPadRight_norm] using hD)
  · intro i j hji
    exact htri i (Fin.castAdd s j) hji

theorem qrRectangular_kernel_C0 (b : ℕ) (hb : 2 ≤ b) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) (Y : Matrix (Fin m) (Fin r) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    ∃ Z : Matrix (Fin m) (Fin m) ℂ, ∃ Δ : Matrix (Fin m) (Fin r) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      Y + Δ = Z * qrRectangularR b hr Y ∧
      spectralNorm (qrRectangularQ b hr Y - Z) ≤
        (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ∧
      qrRectangularNorm Δ ≤
        (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b * qrRectangularNorm Y ∧
      (∀ i : Fin m, ∀ j : Fin r, j.val < i.val → qrRectangularR b hr Y i j = 0) ∧
      (qrThinColumns hr Z).conjTranspose * qrThinColumns hr Z = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rcases qrRectangular_kernel_C0_append b hb r s hm Y hkernel with
    ⟨Z, Δ, hZ, hf, hQ, hD, htri⟩
  refine ⟨Z, Δ, hZ, ?_, ?_, hD, ?_, qrThinColumns_gram hr Z hZ⟩
  · change Y + Δ = Z * qrThinColumns hr (qrHouseholderR b (qrPadToSquare hr Y))
    rw [qrPadToSquare_eq_padRight]
    exact hf
  · simpa only [qrRectangularQ, qrPadToSquare_eq_padRight] using hQ
  · intro i j hij
    change qrHouseholderR b (qrPadToSquare hr Y) i (Fin.castLE hr j) = 0
    rw [qrPadToSquare_eq_padRight]
    exact htri i j hij

end SchurFormal
