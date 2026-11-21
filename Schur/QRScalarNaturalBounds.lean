module
public import Schur.ScalarNaturalBounds
public import Schur.QRPhaseProgram
public import Schur.QRCoefficientProgram
public import Schur.QRLeadingProgram
public import Schur.InverseKernelDivProgram
public section
namespace SchurFormal
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem QRPhaseVM.phase_no_native_writes :
    ∀pc,∀r,¬writesNatural (QRPhaseVM.phaseProgram.code pc) r := by
  intro pc r
  fin_cases pc <;> simp [QRPhaseVM.phaseProgram,writesNatural]

theorem QRPhaseVM.phase_natural_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState QRPhaseVM.phaseProgram) (steps : ℕ) :
    ∀r,(runFrom QRPhaseVM.phaseProgram A tape s steps).naturals r=s.naturals r := by
  intro r
  exact runFrom_natural_frame A tape s r steps
    (fun _ _=>QRPhaseVM.phase_no_native_writes _ r)

theorem QRCoefficientVM.coefficient_no_native_writes :
    ∀pc,∀r,¬writesNatural (QRCoefficientVM.coefficientProgram.code pc) r := by
  intro pc r
  fin_cases pc <;> simp [QRCoefficientVM.coefficientProgram,writesNatural]

theorem QRCoefficientVM.coefficient_natural_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState QRCoefficientVM.coefficientProgram) (steps : ℕ) :
    ∀r,(runFrom QRCoefficientVM.coefficientProgram A tape s steps).naturals r=s.naturals r := by
  intro r
  exact runFrom_natural_frame A tape s r steps
    (fun _ _=>QRCoefficientVM.coefficient_no_native_writes _ r)

theorem QRLeadingVM.leading_no_native_writes :
    ∀pc,∀r,¬writesNatural (QRLeadingVM.leadingProgram.code pc) r := by
  intro pc r
  fin_cases pc <;> simp [QRLeadingVM.leadingProgram,writesNatural]

theorem QRLeadingVM.leading_natural_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState QRLeadingVM.leadingProgram) (steps : ℕ) :
    ∀r,(runFrom QRLeadingVM.leadingProgram A tape s steps).naturals r=s.naturals r := by
  intro r
  exact runFrom_natural_frame A tape s r steps
    (fun _ _=>QRLeadingVM.leading_no_native_writes _ r)

theorem QRRealDivVM.realDiv_no_natural_arithmetic :
    NoNaturalArithmetic QRRealDivVM.realDivProgram := by
  intro pc
  fin_cases pc <;> trivial

theorem QRRealDivVM.realDiv_literal_bound (M : ℕ) (hM:1≤M) :
    NativeLiteralBound QRRealDivVM.realDivProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [QRRealDivVM.realDivProgram] at hc <;> cases hc <;> omega

theorem QRRealDivVM.realDiv_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState QRRealDivVM.realDivProgram) (M : ℕ)
    (hM:1≤M) (hNat:∀r,s.naturals r≤M) :
    ∀t,∀r,(runFrom QRRealDivVM.realDivProgram A tape s t).naturals r≤M :=
  runFrom_naturals_without_arithmetic A tape s M QRRealDivVM.realDiv_no_natural_arithmetic
    (QRRealDivVM.realDiv_literal_bound M hM) hNat

theorem InverseDivVM.complexDiv_no_natural_arithmetic :
    NoNaturalArithmetic InverseDivVM.complexDivProgram := by
  intro pc
  fin_cases pc <;> trivial

theorem InverseDivVM.complexDiv_literal_bound (M : ℕ) (hM:1≤M) :
    NativeLiteralBound InverseDivVM.complexDivProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [InverseDivVM.complexDivProgram] at hc <;> cases hc <;> omega

theorem InverseDivVM.complexDiv_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState InverseDivVM.complexDivProgram) (M : ℕ)
    (hM:1≤M) (hNat:∀r,s.naturals r≤M) :
    ∀t,∀r,(runFrom InverseDivVM.complexDivProgram A tape s t).naturals r≤M :=
  runFrom_naturals_without_arithmetic A tape s M InverseDivVM.complexDiv_no_natural_arithmetic
    (InverseDivVM.complexDiv_literal_bound M hM) hNat

end SchurFormal

