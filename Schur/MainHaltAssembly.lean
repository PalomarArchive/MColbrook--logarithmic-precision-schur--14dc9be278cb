module
public import Schur.MainTheoremAssembly
public import Schur.MachineSafety
public import Schur.StorageInvariant
public import Schur.ExecutionComposition
public section
namespace SchurFormal
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem execution_eq_runFrom_initial {n cap:ℕ} (P:Program)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap) (steps:ℕ):
    execution P A kd kp tape steps=runFrom P A tape (initialState P n kd kp) steps:=by
  induction steps with
  | zero=>rfl
  | succ steps ih=>simp only [execution,runFrom,ih]

theorem execution_stable_after_halt {n cap:ℕ} (P:Program)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap)
    (steps base:ℕ) (halt:(execution P A kd kp tape steps).status=.halted base)
    (later:ℕ) (hle:steps≤later):
    execution P A kd kp tape later=execution P A kd kp tape steps:=by
  have hs:(execution P A kd kp tape steps).status≠.running:=by rw [halt];intro hh;cases hh
  have result:=execution_eq_after_stop P A kd kp tape steps (later-steps) hs
  simpa only [Nat.add_sub_of_le hle] using result

theorem runWithinBounds_of_halted {n cap:ℕ} (P:Program)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap)
    (steps base b words:ℕ) (hle:steps≤cap)
    (halt:(execution P A kd kp tape steps).status=.halted base)
    (precision:(execution P A kd kp tape steps).precision=some b)
    (hb:2≤b) (hbword:b≤words)
    (native:∀t,t≤steps → ∀i,((execution P A kd kp tape t).naturals i).bits.length≤words)
    (tri:UpperTriangular (representedOutput (n:=n) (execution P A kd kp tape steps)).2):
    RunWithinBounds P A kd kp cap (words:ℝ) tape:=by
  have final:=execution_stable_after_halt P A kd kp tape steps base halt cap hle
  refine ⟨⟨base,by rw [final];exact halt⟩,⟨b,hb,by rw [final];exact precision,
    by exact_mod_cast hbword⟩,executionCost_le_steps P A kd kp tape cap,?_,?_⟩
  · intro t _
    have natives:∀i,((execution P A kd kp tape t).naturals i).bits.length≤words:=by
      by_cases ht:t≤steps
      · exact native t ht
      · rw [execution_stable_after_halt P A kd kp tape steps base halt t (by omega)]
        exact native steps le_rfl
    refine ⟨fun i=>by exact_mod_cast natives i,?_⟩
    intro chosen hp
    exact (executionStorageFits P A kd kp tape t chosen hp).2
  · rw [final]
    exact tri

theorem good_output_of_halted_pair {n cap:ℕ} (P:Program)
    (A Q T:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap)
    (steps base:ℕ) (delta:ℝ) (hle:steps≤cap)
    (halt:(execution P A kd kp tape steps).status=.halted base)
    (pair:representedOutput (n:=n) (execution P A kd kp tape steps)=(Q,T))
    (residual:spectralNorm (A-Q*T*Q.conjTranspose)≤delta)
    (orthogonal:spectralNorm (Q.conjTranspose*Q-1)≤delta):
    GoodOutput P A kd kp cap delta tape:=by
  have final:=execution_stable_after_halt P A kd kp tape steps base halt cap hle
  unfold GoodOutput
  rw [final,pair]
  exact ⟨residual,orthogonal⟩

theorem execution_halted_states_equal {n cap:ℕ} (P:Program)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap)
    (first second baseFirst baseSecond:ℕ)
    (hfirst:(execution P A kd kp tape first).status=.halted baseFirst)
    (hsecond:(execution P A kd kp tape second).status=.halted baseSecond):
    execution P A kd kp tape first=execution P A kd kp tape second:=by
  rcases le_total first second with h|h
  · exact (execution_stable_after_halt P A kd kp tape first baseFirst hfirst second h).symm
  · exact execution_stable_after_halt P A kd kp tape second baseSecond hsecond first h

theorem good_output_of_eventual_halted_pair {n cap:ℕ} (P:Program)
    (A Q T:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (tape:FairBitTape cap)
    (stopped base candidate candidateBase:ℕ) (delta:ℝ) (hle:stopped≤cap)
    (halt:(execution P A kd kp tape stopped).status=.halted base)
    (candidateHalt:(execution P A kd kp tape candidate).status=.halted candidateBase)
    (pair:representedOutput (n:=n) (execution P A kd kp tape candidate)=(Q,T))
    (residual:spectralNorm (A-Q*T*Q.conjTranspose)≤delta)
    (orthogonal:spectralNorm (Q.conjTranspose*Q-1)≤delta):GoodOutput P A kd kp cap delta tape:=by
  have final:=execution_stable_after_halt P A kd kp tape stopped base halt cap hle
  have same:=execution_halted_states_equal P A kd kp tape stopped candidate base candidateBase halt candidateHalt
  unfold GoodOutput
  rw [final,same,pair]
  exact ⟨residual,orthogonal⟩

end SchurFormal
