module
public import Schur.NativePlanBudgetGrowth
public import Schur.NativeScheduleCircuitGrowthContracts
public import Schur.NativeScheduleCircuitProgramCost
public import Schur.NativeScheduleCircuitProgramValues
public import Schur.NativeScheduleCircuitInitialBounds
public import Schur.ControlWordLengths
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl NativeControl.Compiler ControlGrowth Operational
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def parameterNaturalBound (n kd kp:ℕ) : ℕ :=
  parameterBudget.growth (initialTable n kd kp) (parameterInitialBound n kd kp)

theorem parameterNaturalBound_exponential : NatExponentialBound parameterNaturalBound :=
  parameterPlan.budget_growth (by decide : 3 ≤ 441) parameterContracts parameterGrowthContracts
    initialTable parameterInitialBound parameterInitialBound_exponential
    (fun n kd kp _=>parameterInitialBound_table n kd kp)
    parameterPlan_safe parameterPlan_cost_linear

theorem parameterNaturalBitLength_linear :
    LinearBound (fun n kd kp=>(parameterNaturalBound n kd kp).bits.length) :=
  bitLength_linear_of_exponential parameterNaturalBound_exponential

theorem parameter_program_all_naturals_bound (n kd kp:ℕ) (hv:Valid n kd kp)
    {m cap:ℕ} (A:Matrix (Fin m) (Fin m) ℂ) (tape:Fin cap→Bool)
    (s:MachineState parameterEvaluator.program) (hpc:s.pc=0) (hs:s.status=.running)
    (hvalues:∀i,s.naturals (tableRegister parameterEvaluator.program 441
      parameterEvaluator.tableFits i)=initialTable n kd kp i)
    (hM:∀r,s.naturals r ≤ parameterInitialBound n kd kp) :
    ∀t,∀r,(runFrom parameterEvaluator.program A tape s t).naturals r ≤ parameterNaturalBound n kd kp :=
  parameterBudget.cap (initialTable n kd kp) (parameterPlan_safe n kd kp hv)
    A tape s hpc hs hvalues (parameterInitialBound n kd kp) hM

theorem parameter_initial_state_naturals_bound (n kd kp:ℕ) (hv:Valid n kd kp)
    {m cap:ℕ} (A:Matrix (Fin m) (Fin m) ℂ) (tape:Fin cap→Bool) :
    ∀t,∀r,(runFrom parameterEvaluator.program A tape
      (SchurFormal.initialState parameterEvaluator.program n kd kp) t).naturals r ≤
        parameterNaturalBound n kd kp := by
  apply parameter_program_all_naturals_bound n kd kp hv A tape _ rfl rfl
    (initialTable_initialState parameterEvaluator.program parameterEvaluator.tableFits n kd kp)
  intro r
  dsimp only [SchurFormal.initialState]
  split_ifs <;> unfold parameterInitialBound <;> omega

theorem parameter_prefix_bitLength_linear :
    ∃C:ℕ,∀n kd kp,Valid n kd kp →
      ∀m cap (A:Matrix (Fin m) (Fin m) ℂ) (tape:Fin cap→Bool) t r,
        ((runFrom parameterEvaluator.program A tape
          (SchurFormal.initialState parameterEvaluator.program n kd kp) t).naturals r).bits.length ≤
            C*inputScale n kd kp := by
  obtain ⟨C,hC⟩:=parameterNaturalBitLength_linear
  refine ⟨C,fun n kd kp hv m cap A tape t r=>?_⟩
  have h:=parameter_initial_state_naturals_bound n kd kp hv A tape t r
  have hsize:=Nat.size_le_size h
  simp only [←Nat.size_eq_bits_len] at hsize
  exact hsize.trans (hC n kd kp hv)

theorem parameter_prefix_bitLength_requested :
    ∃C:ℝ,0<C ∧ ∀n kd kp,0<n →
      ∀delta p:ℝ,0<delta → delta<1/2 → 0<p → p<1/2 →
        RequestEncoding delta kd → RequestEncoding p kp →
        ∀m cap (A:Matrix (Fin m) (Fin m) ℂ) (tape:Fin cap→Bool) t r,
          (((runFrom parameterEvaluator.program A tape
            (SchurFormal.initialState parameterEvaluator.program n kd kp) t).naturals r).bits.length:ℝ) ≤
              C*logarithmicScale n delta p := by
  obtain ⟨C,hC,hBound⟩:=bitLength_original_request_bound parameterNaturalBound_exponential
  refine ⟨C,hC,fun n kd kp hn delta p hd hd1 hp hp1 hkd hkp m cap A tape t r=>?_⟩
  have hv:=requestEncoding_valid n kd kp hn delta p hd1 hp1 hkd hkp
  have h:=parameter_initial_state_naturals_bound n kd kp hv A tape t r
  have hsize:=Nat.size_le_size h
  simp only [←Nat.size_eq_bits_len] at hsize
  have hsizeR:
      (((runFrom parameterEvaluator.program A tape
        (SchurFormal.initialState parameterEvaluator.program n kd kp) t).naturals r).bits.length:ℝ) ≤
          ((parameterNaturalBound n kd kp).bits.length:ℝ) := by exact_mod_cast hsize
  exact hsizeR.trans (hBound n kd kp hn delta p hd hd1 hp hp1 hkd hkp)

#print axioms parameterInitialBound_table
#print axioms parameterInitialBound_exponential
#print axioms parameterNaturalBound_exponential
#print axioms parameterNaturalBitLength_linear
#print axioms parameter_program_all_naturals_bound
#print axioms parameter_initial_state_naturals_bound
#print axioms parameter_prefix_bitLength_linear
#print axioms parameter_prefix_bitLength_requested
end SchurFormal.NativeSchedule.Circuit
