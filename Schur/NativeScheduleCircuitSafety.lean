module
public import Schur.NativeScheduleCircuitCertificate
public import Schur.NativeCircuitSafety
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem meaning16_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning16 := by
  exact ((ell_correct n kd kp hv).2).2.1

theorem node16_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node16.sources i))) node16.formula := by
  have hs := meaning16_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning19_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning19 := by
  exact (width_correct n kd kp hv).2

theorem node19_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node19.sources i))) node19.formula := by
  have hs := meaning19_safe n kd kp hv
  exact ⟨trivial,hs.2⟩

theorem meaning23_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning23 := by
  exact ((sigma_correct n kd kp hv).2.1).1

theorem node23_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node23.sources i))) node23.formula := by
  have hs := meaning23_safe n kd kp hv
  exact ⟨trivial,hs.2⟩

theorem meaning30_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning30 := by
  exact (amplitudeExponent_correct n kd kp hv).2

theorem node30_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node30.sources i))) node30.formula := by
  have hs := meaning30_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning41_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning41 := by
  exact (condition_correct n kd kp hv).2.1

theorem node41_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node41.sources i))) node41.formula := by
  have hs := meaning41_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning57_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning57 := by
  exact (gap_correct n kd kp hv).2.2

theorem node57_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node57.sources i))) node57.formula := by
  have hs := meaning57_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning80_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning80 := by
  exact (depth_correct n kd kp hv).2

theorem node80_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node80.sources i))) node80.formula := by
  have hs := meaning80_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning94_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning94 := by
  exact (gridWord_correct n kd kp hv).2

theorem node94_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node94.sources i))) node94.formula := by
  have hs := meaning94_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning132_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning132 := by
  exact (range_correct n kd kp hv).2.2

theorem node132_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node132.sources i))) node132.formula := by
  have hs := meaning132_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning180_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning180 := by
  exact (word_correct n kd kp hv).2

theorem node180_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node180.sources i))) node180.formula := by
  have hs := meaning180_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning189_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning189 := by
  exact ((series_correct n kd kp hv).2).2

theorem node189_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node189.sources i))) node189.formula := by
  have hs := meaning189_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning197_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning197 := by
  exact (signThreshold_correct n kd kp hv).2

theorem node197_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node197.sources i))) node197.formula := by
  have hs := meaning197_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning200_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning200 := by
  exact (newton_correct n kd kp hv).2

theorem node200_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node200.sources i))) node200.formula := by
  have hs := meaning200_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning328_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning328 := by
  exact (kernelBits_correct n kd kp hv).2

theorem node328_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node328.sources i))) node328.formula := by
  have hs := meaning328_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning340_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning340 := by
  exact (samplerBits_correct n kd kp hv).2

theorem node340_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node340.sources i))) node340.formula := by
  have hs := meaning340_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning346_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning346 := by
  exact (((coefficientBits_correct n kd kp hv).2).1).2

theorem node346_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node346.sources i))) node346.formula := by
  have hs := meaning346_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem meaning440_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (inputData n kd kp) meaning440 := by
  exact (magnitudeExponent_correct n kd kp hv).2

theorem node440_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    Expr.Safe (fun i => eval (inputData n kd kp) (table (node440.sources i))) node440.formula := by
  have hs := meaning440_safe n kd kp hv
  exact ⟨trivial,trivial,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩

theorem circuit_safe (n kd kp : ℕ) (hv : Valid n kd kp) :
    SafeCircuit table (inputData n kd kp) nodes := by
  exact
  ⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node16_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨node19_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node23_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node30_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node41_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node57_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node80_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node94_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node132_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node180_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node189_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node197_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨node200_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node328_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node340_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node346_safe n kd kp hv,⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨(by trivial),⟨node440_safe n kd kp hv,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem circuit_safe_each (n kd kp : ℕ) (hv : Valid n kd kp) :
    ∀ node ∈ nodes,
      Expr.Safe (fun i => eval (inputData n kd kp) (table (node.sources i))) node.formula :=
  (safeCircuit_iff table (inputData n kd kp) nodes).mp (circuit_safe n kd kp hv)

end SchurFormal.NativeSchedule.Circuit
