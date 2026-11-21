module
public import Schur.PrecisionGrowth
public import Schur.RequestGrowthTransfer
public import Schur.WorkBound
public section
namespace SchurFormal.ControlGrowth
open SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem linear_common_majorant {I : Type*} [Fintype I]
    (f : I → ℕ → ℕ → ℕ → ℕ) (hf : ∀ i, LinearBound (f i)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ i n kd kp, Valid n kd kp →
      f i n kd kp ≤ C*inputScale n kd kp := by
  classical
  choose C hC using hf
  refine ⟨1+∑ i,C i,by omega,fun i n kd kp hv => ?_⟩
  exact (hC i n kd kp hv).trans (Nat.mul_le_mul_right _ (by
    have hi : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j hj => Nat.zero_le (C j)) (Finset.mem_univ i)
    omega))

theorem numericalWork_inputScale :
    ∃ C : ℝ, 0 < C ∧ ∀ n kd kp, Valid n kd kp →
      let p := requestParameters n kd kp
      cappedNumericalWork (n : ℝ) p.D p.N p.J p.mU ≤
        C*(n : ℝ)^3*(inputScale n kd kp : ℝ)^2 := by
  let counts : Fin 4 → ℕ → ℕ → ℕ → ℕ :=
    ![fun n kd kp => (requestParameters n kd kp).D,
      fun n kd kp => (requestParameters n kd kp).N,
      fun n kd kp => (requestParameters n kd kp).J,
      fun n kd kp => (requestParameters n kd kp).mU]
  have hcounts : ∀ i, LinearBound (counts i) := by
    intro i
    fin_cases i
    · exact subdivisionDepth_linear
    · exact NewtonCount_linear
    · exact samplerSeries_linear
    · exact samplerWord_linear
  obtain ⟨a,ha,hab⟩ := linear_common_majorant counts hcounts
  refine ⟨3*(a : ℝ)*((a : ℝ)+1),by positivity,?_⟩
  intro n kd kp hv
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
  have hS1 : (1 : ℝ) ≤ inputScale n kd kp := by
    exact_mod_cast inputScale_pos n kd kp
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  apply cappedNumericalWork_le _ _ _ _ _ _ _ hn1 hS1 ha1
    (by positivity) (by positivity) (by positivity) (by positivity)
  · exact_mod_cast hab (0 : Fin 4) n kd kp hv
  · exact_mod_cast hab (1 : Fin 4) n kd kp hv
  · exact_mod_cast hab (2 : Fin 4) n kd kp hv
  · exact_mod_cast hab (3 : Fin 4) n kd kp hv

theorem numericalWork_requested_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n kd kp, 0 < n →
      ∀ delta p : ℝ, 0 < delta → delta < 1/2 → 0 < p → p < 1/2 →
      RequestEncoding delta kd → RequestEncoding p kp →
      let q := requestParameters n kd kp
      cappedNumericalWork (n : ℝ) q.D q.N q.J q.mU ≤
        C*(n : ℝ)^3*logarithmicScale n delta p^2 := by
  obtain ⟨a,ha,hab⟩ := numericalWork_inputScale
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a*(3/Real.log 2)^2,by positivity,?_⟩
  intro n kd kp hn delta p hd hdhalf hp hphalf hkd hkp
  have hv := requestEncoding_valid n kd kp hn delta p hdhalf hphalf hkd hkp
  have hs := inputScale_le_requested_log n kd kp hn delta p hd hdhalf hp hphalf hkd hkp
  have hS : (0 : ℝ) ≤ inputScale n kd kp := Nat.cast_nonneg _
  have hL : 0 < logarithmicScale n delta p :=
    lt_trans (by positivity) (logarithmicScale_lower n hn delta p hd hdhalf hp hphalf)
  calc
    _ ≤ a*(n : ℝ)^3*(inputScale n kd kp : ℝ)^2 := hab n kd kp hv
    _ ≤ a*(n : ℝ)^3*((3/Real.log 2)*logarithmicScale n delta p)^2 := by
      gcongr
    _ = _ := by ring

theorem requestedPrecision_logarithmic :
    ∃ C : ℝ, 0 < C ∧ ∀ n kd kp, 0 < n →
      ∀ delta p : ℝ, 0 < delta → delta < 1/2 → 0 < p → p < 1/2 →
      RequestEncoding delta kd → RequestEncoding p kp →
      (requestedPrecision n kd kp : ℝ) ≤ C*logarithmicScale n delta p :=
  linear_to_requested_log requestedPrecision_linear

end SchurFormal.ControlGrowth
