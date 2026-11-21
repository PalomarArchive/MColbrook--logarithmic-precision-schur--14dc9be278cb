module
public import Schur.InitialFormationAllPaths
public import Schur.QRLinkedLiteralBounds
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem bounded_update {α : Type} [DecidableEq α] (f : α→ℕ) (i : α) (v M : ℕ)
    (hf : ∀r,f r≤M) (hv : v≤M) : ∀r,Function.update f i v r≤M := by
  intro r
  by_cases h : r=i
  · simpa [Function.update_apply,h] using hv
  · simpa [Function.update_apply,h] using hf r

theorem formation_initialize_natural_reset (s : MachineState formationProgram) (n M : ℕ)
    (hn : s.naturals 128=n) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hcount : 2*n*n≤M) : ∀r,(formationInitialize s).naturals r≤M := by
  have sizeBound : s.naturals 128*s.naturals 128≤M:=by rw [hn];nlinarith
  have countBound : (s.naturals 128*s.naturals 128)*2≤M:=by rw [hn];nlinarith
  have h0:=bounded_update s.naturals 140 0 M hNat (by omega)
  have h1:=bounded_update _ 141 1 M h0 (by omega)
  have h2:=bounded_update _ 142 2 M h1 hM
  have h3:=bounded_update _ 143 0 M h2 (by omega)
  have h4:=bounded_update _ 137 0 M h3 (by omega)
  have h5:=bounded_update _ 138 (s.naturals 128*s.naturals 128) M h4 sizeBound
  have h6:=bounded_update _ 139 ((s.naturals 128*s.naturals 128)*2) M h5 countBound
  have h7:=bounded_update _ 3 ((s.naturals 128*s.naturals 128)*2) M h6 countBound
  have h8:=bounded_update _ 4 (s.naturals 129) M h7 (hNat 129)
  exact h8

theorem formation_sample_start_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(formationSampleStart s).naturals r≤M := by
  intro r
  simp only [formationSampleStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem formation_counted_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(formationCounted s).naturals r≤M := by
  intro r
  simp only [formationCounted,Function.update_apply]
  split_ifs <;> exact hNat _

theorem formation_coefficient_ready_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(formationCoefficientReady s).naturals r≤M := by
  intro r
  simp only [formationCoefficientReady,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem formation_divide_start_natural_reset (s : MachineState formationProgram) (b M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(formationDivideStart s b).naturals r≤M :=
  formation_coefficient_ready_natural_reset (formationRootLoaded (formationCounted s) b) M
    (formation_counted_natural_reset s M hNat)

theorem formation_scale_start_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(formationScaleStart s).naturals r≤M := by
  intro r
  simp only [formationScaleStart,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem formation_add_start_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(formationAddStart s).naturals r≤M := by
  intro r
  simp only [formationAddStart,Function.update_apply]
  split_ifs <;> exact hNat _

theorem formation_rejected_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hM : 1≤M) (hNat : ∀r,s.naturals r≤M) : ∀r,(formationRejected s).naturals r≤M := by
  intro r
  simp only [formationRejected,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem formation_sample_rejected_natural_reset (s : MachineState formationProgram) (M : ℕ)
    (hM : 1≤M) (hNat : ∀r,s.naturals r≤M) : ∀r,(formationSampleRejected s).naturals r≤M := by
  intro r
  simp only [formationSampleRejected,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem component_literal_bound (op : RealOperation) (rightMemory : Bool) (M : ℕ) (hM : 1≤M) :
    NativeLiteralBound (ComponentArithmeticVM.componentProgram op rightMemory) M := by
  intro pc dst k next hc
  change Fin 19 at pc
  fin_cases pc <;> simp only [ComponentArithmeticVM.componentProgram] at hc
  all_goals try split_ifs at hc
  all_goals cases hc <;> omega

theorem formation_literal_bound (M : ℕ) (hM : 2≤M)
    (matrixLiteral : NativeLiteralBound SamplerMatrixVM.matrixProgram M) :
    NativeLiteralBound formationProgram M := by
  apply linkedProgram_natural_literal_bound formationShape formationConstants formationFallback formationBlocks M
  · intro pc dst k next hc
    unfold formationFallback at hc
    split at hc <;> cases hc <;> omega
  · intro block hb
    simp only [formationBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact InputMatrixVM.input_literal_bound M hM
    · exact matrixLiteral
    · exact component_literal_bound .div false M (by omega)
    · exact component_literal_bound .mul false M (by omega)
    · exact component_literal_bound .add true M (by omega)

theorem formation_control_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (M : ℕ) (hM : 2≤M)
    (literal : NativeLiteralBound formationProgram M) (hNat : ∀r,s.naturals r≤M) :
    ∀t,t≤16 → ∀r,(runFrom formationProgram A tape s t).naturals r≤M^(2^16) :=
  runFrom_prefix_naturals_bound A tape s M 16 hM literal hNat

end SchurFormal.InitialFormationVM
