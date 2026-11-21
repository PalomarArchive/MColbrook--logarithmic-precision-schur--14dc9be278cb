module
public import Schur.NativeScheduleCircuitProgram
public import Schur.NativeScheduleCircuitCost
public import Schur.RequestGrowthTransfer
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl NativeControl.Compiler ControlGrowth Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem tableCircuitCost_source (exprs : ℕ→Expr) (args : Fin 3→ℕ)
    (items : List AnnotatedNode) :
    tableCircuitCost (fun r=>eval args (exprs r))
        (items.map AnnotatedNode.toCircuitNode)=
      5*circuitCost exprs args items+8*items.length := by
  induction items with
  | nil => rfl
  | cons node items ih =>
    simp only [List.map_cons,tableCircuitCost,circuitCost,List.length_cons,ih]
    omega

theorem parameterPlan_cost (n kd kp : ℕ) (hv : Valid n kd kp) :
    parameterPlan.cost (initialTable n kd kp)=
      5*circuitCost table (inputData n kd kp) nodes+8*nodes.length := by
  have hc:=valueTableCertificate_of_source table (inputData n kd kp) 3 nodes
    circuit_certificate (circuit_safe n kd kp hv)
  exact (parameterPlan.safe_and_cost_of_certificate _ _ hc
    (initialTable_agrees n kd kp)).2.trans
      (tableCircuitCost_source table (inputData n kd kp) nodes)

theorem parameterPlan_cost_linear :
    LinearBound (fun n kd kp=>parameterPlan.cost (initialTable n kd kp)) := by
  obtain ⟨c,hc⟩:=circuit_cost_linear
  refine ⟨5*c+8*nodes.length,?_⟩
  intro n kd kp hv
  change parameterPlan.cost (initialTable n kd kp) <= _
  rw [parameterPlan_cost n kd kp hv]
  have hscale:=inputScale_pos n kd kp
  have hbound:=hc n kd kp hv
  calc
    _ ≤ 5*(c*inputScale n kd kp)+8*nodes.length*inputScale n kd kp := by
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 hbound)
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (8*nodes.length) hscale)
    _ = _ := by ring

theorem parameterPlan_cost_requested :
    ∃ C : ℝ, 0<C ∧ ∀ n kd kp, 0<n →
      ∀ delta p : ℝ, 0<delta → delta<1/2 → 0<p → p<1/2 →
      RequestEncoding delta kd → RequestEncoding p kp →
      (parameterPlan.cost (initialTable n kd kp) : ℝ)≤
        C*logarithmicScale n delta p :=
  linear_to_requested_log parameterPlan_cost_linear

end SchurFormal.NativeSchedule.Circuit
