module

public import Schur.StorageInvariant
public import Schur.FiniteBlockExecution

public section
namespace SchurFormal.Operational
set_option autoImplicit false

theorem runFrom_storageInvariant {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (h : StorageInvariant s) (steps : ℕ) :
    StorageInvariant (runFrom P A tape s steps) := by
  induction steps with
  | zero => exact h
  | succ steps ih => exact transitionStorageInvariant P A tape _ ih

theorem runFrom_storageFits {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (h : StorageInvariant s) (steps b : ℕ)
    (hp : (runFrom P A tape s steps).precision=some b) :
    2≤b ∧ (∀ i,fitsPrecision b ((runFrom P A tape s steps).reals i)) ∧
      ∀ a,fitsPrecision b ((runFrom P A tape s steps).memory a) := by
  have hi := runFrom_storageInvariant P A tape s h steps
  simpa only [StorageInvariant,hp] using hi

theorem projectState_storageInvariant {P Q : Program} (e : RegisterEmbedding P Q)
    (pc : Fin (P.extraLabels+1)) (s : MachineState Q) (h : StorageInvariant s) :
    StorageInvariant (projectState e pc s) := by
  cases hp : s.precision with
  | none =>
    simp only [StorageInvariant,hp] at h
    simp only [StorageInvariant,projectState,hp]
    exact ⟨fun i => h.1 _,h.2⟩
  | some b =>
    simp only [StorageInvariant,hp] at h
    simp only [StorageInvariant,projectState,hp]
    exact ⟨h.1,fun i => h.2.1 _,h.2.2⟩

end SchurFormal.Operational
