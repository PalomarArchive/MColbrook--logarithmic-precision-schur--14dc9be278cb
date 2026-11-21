module
public import Schur.NativeScheduleLate
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def minimumTen (f : Fin 10 → ℝ) : ℝ := min (f 0) (min (f 1) (min (f 2) (min (f 3) (min (f 4) (min (f 5) (min (f 6) (min (f 7) (min (f 8) (f 9)))))))))
@[expose] def minimumExprTen (f : Fin 10 → FractionExpr) : FractionExpr := FractionExpr.minimum (f 0) (FractionExpr.minimum (f 1) (FractionExpr.minimum (f 2) (FractionExpr.minimum (f 3) (FractionExpr.minimum (f 4) (FractionExpr.minimum (f 5) (FractionExpr.minimum (f 6) (FractionExpr.minimum (f 7) (FractionExpr.minimum (f 8) (f 9)))))))))

theorem minimumTen_le (f : Fin 10 → ℝ) (i : Fin 10) :
    minimumTen f ≤ f i := by
  fin_cases i <;> simp [minimumTen,min_le_iff]

theorem le_minimumTen (f : Fin 10 → ℝ) (x : ℝ) (h : ∀ i, x ≤ f i) :
    x ≤ minimumTen f :=
  le_min (h 0) (le_min (h 1) (le_min (h 2) (le_min (h 3) (le_min (h 4) (le_min (h 5) (le_min (h 6) (le_min (h 7) (le_min (h 8) (h 9)))))))))

theorem minimumTen_accuracy (p : PrecisionSchedule.Data) :
    minimumTen (PrecisionSchedule.accuracyRow p) = PrecisionSchedule.minimumAccuracy p := by
  classical
  apply le_antisymm
  · have hm := Finset.min'_mem (PrecisionSchedule.accuracySet p) (PrecisionSchedule.accuracySet_nonempty p)
    obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hm
    change PrecisionSchedule.accuracyRow p i = PrecisionSchedule.minimumAccuracy p at heq
    rw [← heq]
    exact minimumTen_le _ i
  · exact le_minimumTen _ _ (PrecisionSchedule.minimumAccuracy_le p)

theorem minimumExprTen_correct (f : Fin 10 → FractionExpr)
    (g : ℕ → ℕ → ℕ → Fin 10 → ℝ)
    (h : ∀ i, Realises (f i) (fun n kd kp => g n kd kp i)) :
    Realises (minimumExprTen f) (fun n kd kp => minimumTen (g n kd kp)) :=
  realises_min (h 0) (realises_min (h 1) (realises_min (h 2) (realises_min (h 3) (realises_min (h 4) (realises_min (h 5) (realises_min (h 6) (realises_min (h 7) (realises_min (h 8) (h 9)))))))))

end SchurFormal.NativeSchedule
