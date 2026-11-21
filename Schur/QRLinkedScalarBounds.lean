module
public import Schur.QRScalarNaturalBounds
public import Schur.NativeSubroutineBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem linked_no_native_writes_natural_bounds {P Q : Program}
    (e : SubroutineEmbedding P Q)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt:P.code ret=.halt base) (hactive:∀pc,pc≠ret → e.active pc)
    (hNo:∀pc,∀r,¬writesNatural (P.code pc) r)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  have hPrefix:∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M:=by
    apply subroutine_prefix_naturals_bound e ret base hhalt hactive A tape s steps M
      hpc hfinish hNat
    intro t ht r
    rw [runFrom_natural_frame A tape _ r t (fun _ _=>hNo _ r)]
    exact hNat (e.naturals r)
  exact ⟨hPrefix,hPrefix steps le_rfl⟩

theorem linked_without_natural_arithmetic_bounds {P Q : Program}
    (e : SubroutineEmbedding P Q)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt:P.code ret=.halt base) (hactive:∀pc,pc≠ret → e.active pc)
    (hNo:NoNaturalArithmetic P)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) (hLiteral:NativeLiteralBound P M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  have hPrefix:∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M:=by
    apply subroutine_prefix_naturals_bound e ret base hhalt hactive A tape s steps M
      hpc hfinish hNat
    intro t ht r
    exact runFrom_naturals_without_arithmetic A tape
      (projectState e.toRegisterEmbedding 0 s) M hNo hLiteral
      (fun r=>hNat (e.naturals r)) t r
  exact ⟨hPrefix,hPrefix steps le_rfl⟩

theorem linked_qr_phase_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRPhaseVM.phaseProgram Q)
    (hactive:∀pc,pc≠11 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom QRPhaseVM.phaseProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M :=
  linked_no_native_writes_natural_bounds e 11 0 rfl hactive
    QRPhaseVM.phase_no_native_writes A tape s steps M hpc hfinish hNat

theorem linked_qr_coefficient_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRCoefficientVM.coefficientProgram Q)
    (hactive:∀pc,pc≠2 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom QRCoefficientVM.coefficientProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M :=
  linked_no_native_writes_natural_bounds e 2 0 rfl hactive
    QRCoefficientVM.coefficient_no_native_writes A tape s steps M hpc hfinish hNat

theorem linked_qr_leading_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRLeadingVM.leadingProgram Q)
    (hactive:∀pc,pc≠4 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom QRLeadingVM.leadingProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M :=
  linked_no_native_writes_natural_bounds e 4 0 rfl hactive
    QRLeadingVM.leading_no_native_writes A tape s steps M hpc hfinish hNat

theorem linked_qr_real_div_natural_bounds {Q : Program}
    (e : SubroutineEmbedding QRRealDivVM.realDivProgram Q)
    (hactive:∀pc,pc≠7 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ) (hM:1≤M)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom QRRealDivVM.realDivProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M :=
  linked_without_natural_arithmetic_bounds e 7 0 rfl hactive
    QRRealDivVM.realDiv_no_natural_arithmetic A tape s steps M hpc hfinish hNat
    (QRRealDivVM.realDiv_literal_bound M hM)

theorem linked_complex_div_natural_bounds {Q : Program}
    (e : SubroutineEmbedding InverseDivVM.complexDivProgram Q)
    (hactive:∀pc,pc≠21 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ) (hM:1≤M)
    (hpc:s.pc=e.labels 0)
    (hfinish:(runFrom InverseDivVM.complexDivProgram A tape
      (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hNat:∀r,s.naturals r≤M) :
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M) ∧
    ∀r,(runFrom Q A tape s steps).naturals r≤M :=
  linked_without_natural_arithmetic_bounds e 21 0 rfl hactive
    InverseDivVM.complexDiv_no_natural_arithmetic A tape s steps M hpc hfinish hNat
    (InverseDivVM.complexDiv_literal_bound M hM)

end SchurFormal.Operational

