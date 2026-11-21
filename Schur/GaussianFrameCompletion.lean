module

public import Schur.GaussianInvariantFrame

/-! A full unitary sends an arbitrary exact two-frame to prescribed coordinate
positions. No measurable choice of the full unitary is needed. -/

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixCompression SchurFormal.EigenvectorConstruction
set_option backward.isDefEq.respectTransparency false

theorem exists_unitary_coordinate_alignment {n : ℕ}
    (idx : Fin 2 ↪ Fin n)
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    ∃ W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ v, W (U v) = coordinateInclusionIsometry idx v := by
  classical
  let p : Fin n → Fin 2 := fun k =>
    if h : ∃ j : Fin 2, idx j = k then Classical.choose h else 0
  have hp (j : Fin 2) : p (idx j) = j := by
    dsimp [p]
    split_ifs with h
    · apply idx.injective
      exact Classical.choose_spec h
    · exact (h ⟨j, rfl⟩).elim
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun k => U (coordinateVector (p k))
  have hf (j : Fin 2) : f (idx j) = U (coordinateVector j) := by
    dsimp [f]
    rw [hp]
  have ho : Orthonormal ℂ ((Set.range idx).domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    obtain ⟨i, hi⟩ := a.property
    obtain ⟨j, hj⟩ := b.property
    have heq : a = b ↔ i = j := by
      constructor
      · intro h
        apply idx.injective
        rw [hi, hj, h]
      · intro h
        apply Subtype.ext
        rw [← hi, ← hj, h]
    change inner ℂ (f a) (f b) = if a = b then 1 else 0
    rw [← hi, ← hj, hf, hf, U.inner_map_map]
    rw [coordinateVector_inner]
    simp only [heq]
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n))
  have hbidx (j : Fin 2) : b (idx j) = U (coordinateVector j) :=
    (hb (idx j) ⟨j, rfl⟩).trans (hf j)
  have hW (j : Fin 2) :
      b.repr (U (coordinateVector j)) = coordinateVector (idx j) := by
    rw [← hbidx]
    simp [coordinateVector]
  refine ⟨b.repr, ?_⟩
  intro v
  calc
    b.repr (U v) = b.repr (U (∑ j : Fin 2, v j • coordinateVector j)) :=
      congrArg (fun x => b.repr (U x)) (euclidean_coordinate_sum v)
    _ = ∑ j : Fin 2, v j • coordinateVector (idx j) := by
      simp only [map_sum, map_smul, hW]
    _ = coordinateInclusionIsometry idx (∑ j : Fin 2, v j • coordinateVector j) := by
      simp only [map_sum, map_smul, coordinateInclusionIsometry_coordinate]
    _ = coordinateInclusionIsometry idx v :=
      congrArg (coordinateInclusionIsometry idx) (euclidean_coordinate_sum v).symm

#print axioms exists_unitary_coordinate_alignment
end SchurFormal.Gaussian
