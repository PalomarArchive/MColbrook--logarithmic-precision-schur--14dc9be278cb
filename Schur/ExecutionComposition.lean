module

public import Schur.RegisterFrame

public section

namespace SchurFormal.Operational

set_option autoImplicit false

theorem runFrom_add {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (first rest : ℕ) :
    runFrom P A tape s (first + rest) = runFrom P A tape (runFrom P A tape s first) rest := by
  induction rest with
  | zero => rfl
  | succ rest ih =>
    change transition P A tape (runFrom P A tape s (first + rest)) =
      transition P A tape (runFrom P A tape (runFrom P A tape s first) rest)
    rw [ih]

theorem transition_of_not_running {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (hs : s.status ≠ .running) : transition P A tape s = s := by
  cases hstatus : s.status with
  | running => exact False.elim (hs hstatus)
  | fault => simp [transition, hstatus]
  | halted base => simp [transition, hstatus]

theorem runFrom_of_not_running {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (hs : s.status ≠ .running) (steps : ℕ) :
    runFrom P A tape s steps = s := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change transition P A tape (runFrom P A tape s steps) = s
    rw [ih, transition_of_not_running A tape s hs]

theorem transition_running_prior {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (h : (transition P A tape s).status = .running) :
    s.status = .running := by
  by_contra hs
  rw [transition_of_not_running A tape s hs] at h
  exact hs h

theorem runFrom_running_prefix {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (steps : ℕ)
    (h : (runFrom P A tape s steps).status = .running) (i : ℕ) (hi : i ≤ steps) :
    (runFrom P A tape s i).status = .running := by
  induction steps generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    simpa [hi0] using h
  | succ steps ih =>
    by_cases hle : i ≤ steps
    · exact ih (transition_running_prior A tape _ h) i hle
    · have heq : i = steps + 1 := by omega
      simpa [heq] using h

theorem runFrom_prefix_avoids_halt {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (steps : ℕ)
    (h : (runFrom P A tape s steps).status = .running)
    (label : Fin (P.extraLabels + 1)) (base : Fin (P.extraNaturals + 3))
    (hcode : P.code label = .halt base) :
    ∀ i < steps, (runFrom P A tape s i).pc ≠ label := by
  intro i hi hpc
  have hnow := runFrom_running_prefix A tape s steps h i (by omega)
  have hnext := runFrom_running_prefix A tape s steps h (i + 1) (by omega)
  change (transition P A tape (runFrom P A tape s i)).status = .running at hnext
  simp [transition, hnow, hpc, hcode] at hnext

end SchurFormal.Operational
