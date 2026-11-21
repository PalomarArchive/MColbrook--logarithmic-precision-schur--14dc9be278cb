module
public import Schur.NativeExpressionCompilerLink
public import Schur.NativePowerTwo
public import Schur.NativeSqrtEntry
public import Schur.SelectorExecution

/-! Native kernels reuse the original checked integer routines unchanged.
Argument locations and the fixed base are prepared in a private static bank. -/

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure KernelResult {P : Program}
    (out : Fin (P.extraNaturals + 3)) (ret : Fin (P.extraLabels + 1))
    (t : MachineState P) (value : ℕ) : Prop where
  pc : t.pc = ret
  status : t.status = .running
  value : t.naturals out = value

structure NativeKernel (value : (Fin 3 → ℕ) → ℕ)
    (safe : (Fin 3 → ℕ) → Prop) (bound : (Fin 3 → ℕ) → ℕ) where
  program : Program
  arguments : Fin 3 ↪ Fin (program.extraNaturals + 3)
  baseRegister : Fin (program.extraNaturals + 3)
  baseValue : ℕ
  baseFree : ∀ i, arguments i ≠ baseRegister
  output : Fin (program.extraNaturals + 3)
  returnPC : Fin (program.extraLabels + 1)
  returnCode : program.code returnPC = .halt output
  native : ∀ pc, NativeOnly (program.code pc)
  correct : ∀ (args : Fin 3 → ℕ), safe args →
    ∀ {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
      (s : MachineState program),
      s.pc = 0 → s.status = .running →
      (∀ i : Fin 3, s.naturals (arguments i) = args i) →
      s.naturals baseRegister = baseValue →
      ∃ steps : ℕ, steps ≤ bound args ∧
        KernelResult output returnPC (runFrom program A tape s steps) (value args)

@[expose] def powerArguments : Fin 3 ↪ Fin (PowerTwoVM.powerProgram.extraNaturals + 3) where
  toFun i := ![3, 0, 1] i
  inj' := by decide

@[expose] def powerTwoKernel :
    NativeKernel (fun args => 2 ^ args 0) (fun _ => True) (fun args => 3 * args 0 + 5) where
  program := PowerTwoVM.powerProgram
  arguments := powerArguments
  baseRegister := 2
  baseValue := 0
  baseFree := by decide
  output := 5
  returnPC := 7
  returnCode := rfl
  native := by decide
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs hbase
    have hwidth : s.naturals 3 = args 0 := hargs 0
    have h := PowerTwoVM.power_evaluate_entry A tape s (args 0) hpc hs hwidth
    exact ⟨3 * args 0 + 5, le_rfl, ⟨h.1, h.2.1, h.2.2⟩⟩

@[expose] def sqrtArguments : Fin 3 ↪ Fin (NativeSqrt.sqrtProgram.extraNaturals + 3) where
  toFun i := ![3, 0, 1] i
  inj' := by decide

@[expose] def ceilingSqrtKernel :
    NativeKernel (fun args => SelectorVM.ceilingSqrt (args 0))
      (fun args => 0 < args 0) (fun args => 8 * Nat.log2 (args 0) + 16) where
  program := NativeSqrt.sqrtProgram
  arguments := sqrtArguments
  baseRegister := 2
  baseValue := 0
  baseFree := by decide
  output := 5
  returnPC := 14
  returnCode := rfl
  native := by decide
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs hbase
    have hu : s.naturals 3 = args 0 := hargs 0
    obtain ⟨k, hk, hstatus, hret, hvalue, hactive⟩ :=
      NativeSqrt.sqrt_entry_return_active A tape s (args 0) hsafe hpc hs hu
    exact ⟨8 * k + 7, by omega, ⟨hret, hstatus, hvalue⟩⟩

@[expose] def rootArguments : Fin 3 ↪ Fin (SelectorVM.selectorProgram.extraNaturals + 3) where
  toFun i := ![0, 3, 1] i
  inj' := by decide

@[expose] noncomputable def rootExponentKernel (k : ℕ) :
    NativeKernel (fun args => SelectorVM.rationalRootExponent (args 0) (args 1) k)
      (fun args => 0 < k ∧ 0 < args 0 ∧ 0 < args 1)
      (fun args => 4 * SelectorVM.rationalRootExponent (args 0) (args 1) k + 6) where
  program := SelectorVM.selectorProgram
  arguments := rootArguments
  baseRegister := 4
  baseValue := 2 ^ k
  baseFree := by decide
  output := 5
  returnPC := 9
  returnCode := rfl
  native := by decide
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs hbase
    have hu : s.naturals 0 = args 0 := hargs 0
    have hv : s.naturals 3 = args 1 := hargs 1
    have h := SelectorVM.rationalRoot_program_returns A tape (args 0) (args 1) k
      hsafe.2.1 hsafe.2.2 hsafe.1 s hpc hs hu hv hbase
    refine ⟨4 * SelectorVM.rationalRootExponent (args 0) (args 1) k + 5, by omega, ?_⟩
    exact ⟨h.2.1, h.1, h.2.2⟩

#print axioms powerArguments
#print axioms powerTwoKernel
#print axioms sqrtArguments
#print axioms ceilingSqrtKernel
#print axioms rootArguments
#print axioms rootExponentKernel
end SchurFormal.NativeControl.Compiler
