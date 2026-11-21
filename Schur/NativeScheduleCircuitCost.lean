module
public import Schur.NativeScheduleCircuitCertificate
public import Schur.NativeScheduleResourcesPrecision
public import Schur.NativeCircuitCostBounds
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem meaning4_cost : CostBound meaning4 :=
  Expr.costBound_follow (delta_resources.2.2) [] (by rfl)

theorem node4_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node4.sources i))) node4.formula =
      Expr.localCost args meaning4 := by rfl

theorem node4_cost_linear : NodeCostLinear table node4 := by
  apply linear_domination meaning4_cost
  intro n kd kp hv
  rw [node4_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning4

theorem meaning5_cost : CostBound meaning5 :=
  Expr.costBound_follow (failure_resources.2.2) [] (by rfl)

theorem node5_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node5.sources i))) node5.formula =
      Expr.localCost args meaning5 := by rfl

theorem node5_cost_linear : NodeCostLinear table node5 := by
  apply linear_domination meaning5_cost
  intro n kd kp hv
  rw [node5_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning5

theorem meaning16_cost : CostBound meaning16 :=
  Expr.costBound_follow (ell_resources.2) [1] (by rfl)

theorem node16_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node16.sources i))) node16.formula =
      Expr.localCost args meaning16 := by rfl

theorem node16_cost_linear : NodeCostLinear table node16 := by
  apply linear_domination meaning16_cost
  intro n kd kp hv
  rw [node16_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning16

theorem meaning19_cost : CostBound meaning19 :=
  Expr.costBound_follow (width_resources.2) [] (by rfl)

theorem node19_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node19.sources i))) node19.formula =
      Expr.localCost args meaning19 := by rfl

theorem node19_cost_linear : NodeCostLinear table node19 := by
  apply linear_domination meaning19_cost
  intro n kd kp hv
  rw [node19_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning19

theorem meaning23_cost : CostBound meaning23 :=
  Expr.costBound_follow (sigma_resources.1.2) [0] (by rfl)

theorem node23_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node23.sources i))) node23.formula =
      Expr.localCost args meaning23 := by rfl

theorem node23_cost_linear : NodeCostLinear table node23 := by
  apply linear_domination meaning23_cost
  intro n kd kp hv
  rw [node23_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning23

theorem meaning30_cost : CostBound meaning30 :=
  Expr.costBound_follow (amplitudeExponent_resources.2) [] (by rfl)

theorem node30_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node30.sources i))) node30.formula =
      Expr.localCost args meaning30 := by rfl

theorem node30_cost_linear : NodeCostLinear table node30 := by
  apply linear_domination meaning30_cost
  intro n kd kp hv
  rw [node30_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning30

theorem meaning31_cost : CostBound meaning31 :=
  Expr.costBound_follow (gamma_resources.2.2) [1] (by rfl)

theorem node31_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node31.sources i))) node31.formula =
      Expr.localCost args meaning31 := by rfl

theorem node31_cost_linear : NodeCostLinear table node31 := by
  apply linear_domination meaning31_cost
  intro n kd kp hv
  rw [node31_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning31

theorem meaning41_cost : CostBound meaning41 :=
  Expr.costBound_follow (condition_resources.1.2) [0] (by rfl)

theorem node41_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node41.sources i))) node41.formula =
      Expr.localCost args meaning41 := by rfl

theorem node41_cost_linear : NodeCostLinear table node41 := by
  apply linear_domination meaning41_cost
  intro n kd kp hv
  rw [node41_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning41

theorem meaning42_cost : CostBound meaning42 :=
  Expr.costBound_follow (condition_resources.1.2) [] (by rfl)

theorem node42_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node42.sources i))) node42.formula =
      Expr.localCost args meaning42 := by rfl

theorem node42_cost_linear : NodeCostLinear table node42 := by
  apply linear_domination meaning42_cost
  intro n kd kp hv
  rw [node42_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning42

theorem meaning57_cost : CostBound meaning57 :=
  Expr.costBound_follow (gap_resources.2.2) [0] (by rfl)

theorem node57_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node57.sources i))) node57.formula =
      Expr.localCost args meaning57 := by rfl

theorem node57_cost_linear : NodeCostLinear table node57 := by
  apply linear_domination meaning57_cost
  intro n kd kp hv
  rw [node57_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning57

theorem meaning58_cost : CostBound meaning58 :=
  Expr.costBound_follow (gap_resources.2.2) [] (by rfl)

theorem node58_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node58.sources i))) node58.formula =
      Expr.localCost args meaning58 := by rfl

theorem node58_cost_linear : NodeCostLinear table node58 := by
  apply linear_domination meaning58_cost
  intro n kd kp hv
  rw [node58_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning58

theorem meaning80_cost : CostBound meaning80 :=
  Expr.costBound_follow (depth_resources.2) [] (by rfl)

theorem node80_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node80.sources i))) node80.formula =
      Expr.localCost args meaning80 := by rfl

theorem node80_cost_linear : NodeCostLinear table node80 := by
  apply linear_domination meaning80_cost
  intro n kd kp hv
  rw [node80_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning80

theorem meaning82_cost : CostBound meaning82 :=
  Expr.costBound_follow (gridStep_resources.2.2) [1] (by rfl)

theorem node82_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node82.sources i))) node82.formula =
      Expr.localCost args meaning82 := by rfl

theorem node82_cost_linear : NodeCostLinear table node82 := by
  apply linear_domination meaning82_cost
  intro n kd kp hv
  rw [node82_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning82

theorem meaning94_cost : CostBound meaning94 :=
  Expr.costBound_follow (gridWord_resources.2) [] (by rfl)

theorem node94_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node94.sources i))) node94.formula =
      Expr.localCost args meaning94 := by rfl

theorem node94_cost_linear : NodeCostLinear table node94 := by
  apply linear_domination meaning94_cost
  intro n kd kp hv
  rw [node94_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning94

theorem meaning132_cost : CostBound meaning132 :=
  Expr.costBound_follow (range_resources.2.2) [0] (by rfl)

theorem node132_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node132.sources i))) node132.formula =
      Expr.localCost args meaning132 := by rfl

theorem node132_cost_linear : NodeCostLinear table node132 := by
  apply linear_domination meaning132_cost
  intro n kd kp hv
  rw [node132_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning132

theorem meaning133_cost : CostBound meaning133 :=
  Expr.costBound_follow (range_resources.2.2) [] (by rfl)

theorem node133_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node133.sources i))) node133.formula =
      Expr.localCost args meaning133 := by rfl

theorem node133_cost_linear : NodeCostLinear table node133 := by
  apply linear_domination meaning133_cost
  intro n kd kp hv
  rw [node133_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning133

theorem meaning173_cost : CostBound meaning173 :=
  Expr.costBound_follow (endpoint_resources.2.2) [] (by rfl)

theorem node173_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node173.sources i))) node173.formula =
      Expr.localCost args meaning173 := by rfl

theorem node173_cost_linear : NodeCostLinear table node173 := by
  apply linear_domination meaning173_cost
  intro n kd kp hv
  rw [node173_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning173

theorem meaning180_cost : CostBound meaning180 :=
  Expr.costBound_follow (word_resources.2) [] (by rfl)

theorem node180_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node180.sources i))) node180.formula =
      Expr.localCost args meaning180 := by rfl

theorem node180_cost_linear : NodeCostLinear table node180 := by
  apply linear_domination meaning180_cost
  intro n kd kp hv
  rw [node180_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning180

theorem meaning189_cost : CostBound meaning189 :=
  Expr.costBound_follow (series_resources.2) [1] (by rfl)

theorem node189_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node189.sources i))) node189.formula =
      Expr.localCost args meaning189 := by rfl

theorem node189_cost_linear : NodeCostLinear table node189 := by
  apply linear_domination meaning189_cost
  intro n kd kp hv
  rw [node189_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning189

theorem meaning197_cost : CostBound meaning197 :=
  Expr.costBound_follow (signThreshold_resources.2) [] (by rfl)

theorem node197_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node197.sources i))) node197.formula =
      Expr.localCost args meaning197 := by rfl

theorem node197_cost_linear : NodeCostLinear table node197 := by
  apply linear_domination meaning197_cost
  intro n kd kp hv
  rw [node197_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning197

theorem meaning200_cost : CostBound meaning200 :=
  Expr.costBound_follow (newton_resources.2) [] (by rfl)

theorem node200_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node200.sources i))) node200.formula =
      Expr.localCost args meaning200 := by rfl

theorem node200_cost_linear : NodeCostLinear table node200 := by
  apply linear_domination meaning200_cost
  intro n kd kp hv
  rw [node200_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning200

theorem meaning328_cost : CostBound meaning328 :=
  Expr.costBound_follow (kernelBits_resources.2) [] (by rfl)

theorem node328_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node328.sources i))) node328.formula =
      Expr.localCost args meaning328 := by rfl

theorem node328_cost_linear : NodeCostLinear table node328 := by
  apply linear_domination meaning328_cost
  intro n kd kp hv
  rw [node328_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning328

theorem meaning340_cost : CostBound meaning340 :=
  Expr.costBound_follow (samplerBits_resources.2) [] (by rfl)

theorem node340_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node340.sources i))) node340.formula =
      Expr.localCost args meaning340 := by rfl

theorem node340_cost_linear : NodeCostLinear table node340 := by
  apply linear_domination meaning340_cost
  intro n kd kp hv
  rw [node340_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning340

theorem meaning346_cost : CostBound meaning346 :=
  Expr.costBound_follow (coefficientBits_resources.2) [0,1] (by rfl)

theorem node346_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node346.sources i))) node346.formula =
      Expr.localCost args meaning346 := by rfl

theorem node346_cost_linear : NodeCostLinear table node346 := by
  apply linear_domination meaning346_cost
  intro n kd kp hv
  rw [node346_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning346

theorem meaning440_cost : CostBound meaning440 :=
  Expr.costBound_follow (magnitudeExponent_resources.2) [] (by rfl)

theorem node440_cost_identity (args : Fin 3→ℕ) :
    Expr.cost (fun i=>eval args (table (node440.sources i))) node440.formula =
      Expr.localCost args meaning440 := by rfl

theorem node440_cost_linear : NodeCostLinear table node440 := by
  apply linear_domination meaning440_cost
  intro n kd kp hv
  rw [node440_cost_identity]
  exact Expr.localCost_le_cost (inputData n kd kp) meaning440

theorem circuit_costs_linear : AllNodeProperties (NodeCostLinear table) nodes := by
  exact
  ⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨node4_cost_linear,⟨node5_cost_linear,⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>131);exact linear_const 131),⟨(by change LinearBound (fun _ _ _=>131);exact linear_const 131),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨node16_cost_linear,⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨node19_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node23_cost_linear,⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node30_cost_linear,⟨node31_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node41_cost_linear,⟨node42_cost_linear,⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node57_cost_linear,⟨node58_cost_linear,⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node80_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node82_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node94_cost_linear,⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node132_cost_linear,⟨node133_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨node173_cost_linear,⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node180_cost_linear,⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node189_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node197_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node200_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>136);exact linear_const 136),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>144);exact linear_const 144),⟨(by change LinearBound (fun _ _ _=>144);exact linear_const 144),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>133);exact linear_const 133),⟨(by change LinearBound (fun _ _ _=>133);exact linear_const 133),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>137);exact linear_const 137),⟨(by change LinearBound (fun _ _ _=>137);exact linear_const 137),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>134);exact linear_const 134),⟨(by change LinearBound (fun _ _ _=>134);exact linear_const 134),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node328_cost_linear,⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>130);exact linear_const 130),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node340_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨node346_cost_linear,⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>64);exact linear_const 64),⟨(by change LinearBound (fun _ _ _=>228);exact linear_const 228),⟨(by change LinearBound (fun _ _ _=>228);exact linear_const 228),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>192);exact linear_const 192),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨(by change LinearBound (fun _ _ _=>320);exact linear_const 320),⟨node440_cost_linear,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem circuit_cost_linear :
    LinearBound (fun n kd kp=>circuitCost table (inputData n kd kp) nodes) :=
  circuitCost_linear table nodes circuit_costs_linear

theorem circuit_cost_each :
    ∀ node∈nodes,NodeCostLinear table node :=
  (allNodeProperties_iff (NodeCostLinear table) nodes).mp circuit_costs_linear

end SchurFormal.NativeSchedule.Circuit
