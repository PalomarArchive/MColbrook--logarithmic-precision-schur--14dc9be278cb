module
public import Schur.SamplerMatrixReady
public import Schur.MachineNaturalBounds
public import Schur.SamplerCachedBounds
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

structure MatrixNaturalResources (M width J : ℕ) : Prop where
  two : 2 ≤ M
  words : 6*2^width ≤ M
  series : (2*J+4)^2 ≤ M
  matrixLiteral : NativeLiteralBound matrixProgram M
  entryLiteral : NativeLiteralBound SamplerEntryVM.cachedEntryProgram M
  pairLiteral : NativeLiteralBound SamplerWordPairVM.pairProgram M
  binadeLiteral : NativeLiteralBound SamplerBinadeVM.binadeProgram M
  logLiteral : NativeLiteralBound SamplerLogVM.logProgram M
  trigLiteral : nativeLiteralBudget SamplerTrigVM.trigProgram+2 ≤ M

theorem initialized_naturals_bound (s : MachineState matrixProgram) (M : ℕ)
    (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M)
    (hreserve : s.naturals 8+s.naturals 6 ≤ M) :
    ∀r,(initialized s).naturals r ≤ M := by
  intro r
  simp only [initialized,Function.update_apply]
  split_ifs <;> first | exact hreserve | exact hNat _ | omega

theorem prepared_naturals_bound (s : MachineState matrixProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(prepared s).naturals r ≤ M := by
  intro r
  simp only [prepared,Function.update_apply]
  split_ifs <;> exact hNat _

theorem stored_naturals_bound (s : MachineState matrixProgram) (base i M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M)
    (haddress : base+2*i+1 ≤ M) (hindex : i+1 ≤ M) :
    ∀r,(stored s base i).naturals r ≤ M := by
  intro r
  simp only [stored,Function.update_apply]
  split_ifs <;> first | exact haddress | exact hindex | exact hNat _

theorem rejected_naturals_bound (s : MachineState matrixProgram) (M : ℕ)
    (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(rejected s).naturals r ≤ M := by
  intro r
  simp only [rejected,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem completed_naturals_bound (s : MachineState matrixProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(completed s).naturals r ≤ M := by
  intro r
  simp only [completed,Function.update_apply]
  split_ifs <;> exact hNat _

theorem matrix_small_prefix {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : FairBitTape cap) (s : MachineState matrixProgram) (M T : ℕ)
    (hM : 2 ≤ M) (hLiteral : NativeLiteralBound matrixProgram M)
    (hNat : ∀r,s.naturals r ≤ M) (hT : T ≤ 16) :
    ∀t,t ≤ T → ∀r,(runFrom matrixProgram A tape s t).naturals r ≤ M^(2^16) := by
  intro t ht r
  exact (runFrom_prefix_naturals_bound A tape s M T hM hLiteral hNat t ht r).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hT))

#print axioms initialized_naturals_bound
#print axioms prepared_naturals_bound
#print axioms stored_naturals_bound
#print axioms rejected_naturals_bound
#print axioms completed_naturals_bound
#print axioms matrix_small_prefix
end SchurFormal.SamplerMatrixVM
