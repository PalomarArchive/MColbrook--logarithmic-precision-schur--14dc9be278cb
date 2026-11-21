module
public import Schur.ChildLabelPropagation
public import Schur.SourceCellCuts
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton EigenvectorConstruction LocalChildMatching CellSubdivision ShiftedSign
set_option backward.isDefEq.respectTransparency false

@[expose] def SpectralCellInvariant {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (cell : Cell) (lam0 : Fin n→ℂ) (eta : ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ C,∀ i,‖z-lam0 i‖ ≤ eta/4 → cell.contains (lam0 i)

theorem similarDiagonal_spectrum_labels {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ) (z : ℂ)
    (hz : z ∈ spectrum ℂ (similarDiagonal V lam)) : ∃ j,z=lam j := by
  have hp := (Matrix.mem_spectrum_iff_isRoot_charpoly (A:=similarDiagonal V lam)).mp hz
  change (similarDiagonal V lam).charpoly.eval z=0 at hp
  rw [Gaussian.charpoly_similarDiagonal,Matrix.charpoly_diagonal] at hp
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hp
  obtain ⟨j,hj,hzero⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨j,sub_eq_zero.mp hzero⟩

theorem root_spectralCellInvariant {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (lam0 : Fin n→ℂ) (eta alphaX alphaY : ℝ)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1) (hnorm : ∀ i,‖lam0 i‖ ≤ 2) :
    SpectralCellInvariant C (rootCell alphaX alphaY) lam0 eta := by
  intro z hz i hi
  exact rootCell_contains_norm alphaX alphaY hx hy (lam0 i) (hnorm i)

theorem spectralCellInvariant_labels {n m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (cell : Cell) (lam0 : Fin n→ℂ) (labels : Fin m→Fin n) (eta : ℝ)
    (hcell : SpectralCellInvariant (similarDiagonal V lam) cell lam0 eta)
    (hmatch : ∀ j,‖lam j-lam0 (labels j)‖ ≤ eta/4) :
    ∀ j,cell.contains (lam0 (labels j)) := by
  intro j
  exact hcell (lam j) (similarDiagonal_eigenvalue_mem_spectrum V lam j) (labels j) (hmatch j)

theorem perturbed_child_spectralCellInvariant {n m r : ℕ}
    (hr : 0 < r) (hrn : r ≤ n)
    (old : Fin m→ℂ) (lam0 : Fin n→ℂ) (oldLabels : Fin m→Fin n)
    (cell : Cell) (horizontal lower : Bool)
    (W : (Matrix (Fin r) (Fin r) ℂ)ˣ) (exactChild : Fin r→ℂ)
    (C : Matrix (Fin r) (Fin r) ℂ)
    (K g eta d : ℝ) (hK : 1 ≤ K) (hg : 0 < g) (heta : 0 < eta) (hd0 : 0 ≤ d)
    (hcond : spectralNorm (W : Matrix (Fin r) (Fin r) ℂ)*
      spectralNorm ((W : Matrix (Fin r) (Fin r) ℂ)⁻¹) ≤ (r : ℝ)*K)
    (hinj : Function.Injective exactChild)
    (hgap : ∀ i j,i≠j → g/2 ≤ ‖old i-old j‖)
    (hgap0 : ∀ i j,i≠j → g ≤ ‖lam0 i-lam0 j‖)
    (holdMatch : ∀ i,‖old i-lam0 (oldLabels i)‖ ≤ eta/4)
    (holdCell : ∀ i,cell.contains (lam0 (oldLabels i)))
    (hsep : ∀ i,eta/2 ≤ |(orientationScalar horizontal*old i).re-cell.midpoint horizontal|)
    (hexact : ∀ j,∃ i,exactChild j=old i ∧
      if lower then (orientationScalar horizontal*old i).re < cell.midpoint horizontal
        else cell.midpoint horizontal < (orientationScalar horizontal*old i).re)
    (hC : spectralNorm (C-similarDiagonal W exactChild) ≤ d)
    (hd : d ≤ eta/(16*(n : ℝ)*K)) (hetag : eta ≤ g/(64*(n : ℝ))) :
    SpectralCellInvariant C (cell.bisect horizontal lower) lam0 eta := by
  have hgapChild : ∀ j k,j≠k → g/2 ≤ ‖exactChild j-exactChild k‖ := by
    intro j k hjk
    obtain ⟨a,ha,hsidea⟩ := hexact j
    obtain ⟨b,hb,hsideb⟩ := hexact k
    have hab : a≠b := by
      intro heq
      apply hjk
      apply hinj
      rw [ha,hb,heq]
    rw [ha,hb]
    exact hgap a b hab
  obtain ⟨U,mu,hdiag,hmu,hclose⟩ := actual_child_matching hr hrn W exactChild C K g eta d
    hK hg heta.le hd0 hcond hgapChild hC hd hetag
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hetaG : eta ≤ g := by
    have hh := (le_div_iff₀ (by positivity : 0 < 64*(n : ℝ))).mp hetag
    nlinarith
  intro z hz label hnear
  rw [hdiag] at hz
  obtain ⟨j,hzj⟩ := similarDiagonal_spectrum_labels U mu z hz
  obtain ⟨i,hi,hside⟩ := hexact j
  have hcloseOld : ‖z-old i‖ ≤ eta/16 := by
    rw [hzj,← hi]
    exact hclose j
  have hnearOld := local_initial_label_distance z (old i) (lam0 (oldLabels i))
    eta hcloseOld (holdMatch i)
  have hagree := local_global_label_agree lam0 g eta hg heta.le hetaG hgap0
    z (oldLabels i) label hnearOld hnear
  have hhalf := separated_half_initial horizontal lower (old i) (lam0 label)
    (cell.midpoint horizontal) eta heta (by rw [← hagree]; exact holdMatch i) (hsep i) hside
  apply bisect_contains cell horizontal lower _ (by rw [← hagree]; exact holdCell i)
  have hcoord (y : ℂ) : (orientationScalar horizontal*y).re=
      if horizontal then y.im else y.re := by
    cases horizontal <;> simp [orientationScalar,Complex.mul_re]
  rw [hcoord] at hhalf
  cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hhalf ⊢ <;>
    exact hhalf.le
end SchurFormal.SubdivisionValue
