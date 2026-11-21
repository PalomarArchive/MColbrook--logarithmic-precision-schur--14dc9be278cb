module
public import Schur.CheckedNewtonArithmeticPhases
public import Schur.InverseQRLiteralBounds
public import Schur.QRLinkedLiteralBounds
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem newton_scan_literal_bound (M:ℕ) (hM:1≤M) : NativeLiteralBound MagnitudeScanVM.scanProgram M := by
  intro pc dst k next hc
  change Fin 13 at pc
  fin_cases pc <;> simp only [MagnitudeScanVM.scanProgram] at hc
  all_goals cases hc <;> omega

theorem newton_component_literal_bound (op:RealOperation) (right:Bool) (M:ℕ) (hM:1≤M) :
    NativeLiteralBound (ComponentArithmeticVM.componentProgram op right) M := by
  intro pc dst k next hc
  change Fin 19 at pc
  fin_cases pc <;> simp only [ComponentArithmeticVM.componentProgram] at hc
  all_goals try split_ifs at hc
  all_goals cases hc <;> omega

theorem newton_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound newtonProgram M := by
  apply linkedProgram_natural_literal_bound newtonShape newtonConstants newtonFallback newtonBlocks M
  · intro pc dst k next hc
    unfold newtonFallback at hc
    split at hc <;> cases hc <;> omega
  · intro block hb
    simp only [newtonBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact newton_scan_literal_bound M (by omega)
      | exact InverseQRVM.inverse_literal_bound M hM
      | exact newton_component_literal_bound _ _ M (by omega)

theorem newton_fixed_prefix {n cap : ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState newtonProgram) (M steps:ℕ) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsteps:steps≤16) :
    ∀t,t≤steps→∀r,(runFrom newtonProgram A tape s t).naturals r≤M^(2^64) := by
  intro t ht r
  exact (runFrom_prefix_naturals_bound A tape s M 16 hM (newton_literal_bound M hM) hNat t (by omega) r).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem initialized_natural_reset (s:MachineState newtonProgram) (b m M:ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hm:s.naturals 96=m) (hcount:2*m*m≤M) :
    ∀r,(initialized s b).naturals r≤M := by
  intro r
  simp only [initialized,Function.update_apply,hm]
  split_ifs <;> first | exact hNat _ | omega

theorem rejected_natural_reset (s:MachineState newtonProgram) (M:ℕ)
    (hM:1≤M) (hNat:∀r,s.naturals r≤M) : ∀r,(rejected s).naturals r≤M := by
  intro r
  simp only [rejected,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem next_iteration_natural_reset (s:MachineState newtonProgram) (j M:ℕ)
    (hNat:∀r,s.naturals r≤M) (hj:s.naturals 103=j) (hnext:j+1≤M) :
    ∀r,(nextIteration s).naturals r≤M := by
  intro r
  simp only [nextIteration,Function.update_apply,hj]
  split_ifs <;> first | exact hnext | exact hNat _

#print axioms newton_scan_literal_bound
#print axioms newton_component_literal_bound
#print axioms newton_literal_bound
#print axioms newton_fixed_prefix
#print axioms initialized_natural_reset
#print axioms rejected_natural_reset
#print axioms next_iteration_natural_reset
end SchurFormal.CheckedNewtonVM
