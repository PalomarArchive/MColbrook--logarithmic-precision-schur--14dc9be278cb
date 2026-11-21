module
public import Schur.TraceProjector
public import Schur.SpectralHalfLabels
public section
namespace SchurFormal.ComputedProjector
set_option backward.isDefEq.respectTransparency false
open MatrixNewton

theorem trace_similarDiagonal {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :
    (similarDiagonal V lam).trace = ∑ i, lam i := by
  unfold similarDiagonal
  rw [Matrix.trace_mul_comm]
  simp only [← mul_assoc,Units.inv_mul,one_mul,Matrix.trace_diagonal]

@[expose] noncomputable def negativeLabels {m : ℕ} (lam : Fin m → ℂ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ¬0 < (lam i).re)

theorem projectorRangeRank_eq_card {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :
    projectorRangeRank V lam = (negativeLabels lam).card := by
  classical
  have ht := negativeProjector_trace_rank V lam
  rw [negativeProjector,trace_similarDiagonal] at ht
  have hre : (∑ i : Fin m, if 0 < (lam i).re then (0 : ℂ) else 1).re =
      ((negativeLabels lam).card : ℝ) := by
    have hs : (∑ i : Fin m, if 0 < (lam i).re then (0 : ℂ) else 1).re =
        ∑ i : Fin m, if 0 < (lam i).re then (0 : ℝ) else 1 := by
      change Complex.reCLM (∑ i : Fin m, if 0 < (lam i).re then (0 : ℂ) else 1) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> rfl
    rw [hs]
    simp [negativeLabels,Finset.sum_ite]
  rw [hre] at ht
  exact_mod_cast ht.symm

theorem rank_zero_all_positive {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (hr : projectorRangeRank V lam=0) : ∀ i, 0 < (lam i).re := by
  classical
  have hc : (negativeLabels lam).card=0 := by rw [← projectorRangeRank_eq_card V lam,hr]
  have he : negativeLabels lam=∅ := Finset.card_eq_zero.mp hc
  intro i
  by_contra hi
  have hm : i ∈ negativeLabels lam := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [he] at hm
  simpa using hm

theorem rank_full_all_nonpositive {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (hr : projectorRangeRank V lam=m) : ∀ i, (lam i).re ≤ 0 := by
  classical
  have hc : (negativeLabels lam).card=(Finset.univ : Finset (Fin m)).card := by
    rw [← projectorRangeRank_eq_card V lam,hr]
    simp
  have he : negativeLabels lam=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hc.ge
  intro i
  have hm : i ∈ negativeLabels lam := by rw [he]; exact Finset.mem_univ _
  have hi : ¬0 < (lam i).re := (Finset.mem_filter.mp hm).2
  linarith

theorem rank_zero_projector_zero {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (hr : projectorRangeRank V lam=0) : negativeProjector V lam=0 := by
  have hp := rank_zero_all_positive V lam hr
  unfold negativeProjector
  have he : (fun i => if 0 < (lam i).re then (0 : ℂ) else 1) = 0 := by
    funext i
    simp only [if_pos (hp i),Pi.zero_apply]
  rw [he]
  simp [similarDiagonal]

theorem rank_full_projector_one {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (hr : projectorRangeRank V lam=m) : negativeProjector V lam=1 := by
  have hp := rank_full_all_nonpositive V lam hr
  unfold negativeProjector
  have he : (fun i => if 0 < (lam i).re then (0 : ℂ) else 1) = 1 := by
    funext i
    simp only [if_neg (not_lt.mpr (hp i)),Pi.one_apply]
  rw [he]
  exact similarDiagonal_one V
end SchurFormal.ComputedProjector
