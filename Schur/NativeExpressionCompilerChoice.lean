module
public import Schur.NativeExpressionCompilerKernelExecution

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

@[expose] def compareProgram : Program where
  realRegisters := 0
  extraNaturals := 2
  extraLabels := 3
  literals := 0
  constants i := Fin.elim0 i
  code pc := match pc.val with
    | 0 => .natural 4 0 1
    | 1 => .naturalLess 0 3 3 2
    | 2 => .natural 4 1 3
    | _ => .halt 4

@[expose] def selectProgram : Program where
  realRegisters := 0
  extraNaturals := 2
  extraLabels := 3
  literals := 0
  constants i := Fin.elim0 i
  code pc := match pc.val with
    | 0 => .naturalEqual 3 2 2 1
    | 1 => .naturalArithmetic .add 4 0 2 3
    | 2 => .naturalArithmetic .add 4 1 2 3
    | _ => .halt 4

@[expose] def choiceArguments :
    Fin 3 ↪ Fin 5 where
  toFun i := ![3, 0, 1] i
  inj' := by decide

theorem compareProgram_evaluate {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (args : Fin 3 → ℕ) (s : MachineState compareProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (choiceArguments i) = args i) :
    ∃ steps : ℕ, steps ≤ 3 ∧
      KernelResult 4 3 (runFrom compareProgram A tape s steps)
        (if args 0 ≤ args 1 then 1 else 0) := by
  have h0 : s.naturals 3 = args 0 := hargs 0
  have h1 : s.naturals 0 = args 1 := hargs 1
  by_cases hle : args 0 ≤ args 1
  · refine ⟨3, le_rfl, ?_⟩
    constructor <;>
      simp [runFrom, transition, compareProgram, hpc, hs, h0, h1, hle,
        Nat.not_lt.mpr hle]
  · refine ⟨2, by omega, ?_⟩
    constructor <;>
      simp [runFrom, transition, compareProgram, hpc, hs, h0, h1, hle,
        Nat.lt_of_not_ge hle]

theorem selectProgram_evaluate {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (args : Fin 3 → ℕ) (s : MachineState selectProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (choiceArguments i) = args i)
    (hbase : s.naturals 2 = 0) :
    KernelResult 4 3 (runFrom selectProgram A tape s 2)
      (if args 0 = 0 then args 2 else args 1) := by
  have h0 : s.naturals 3 = args 0 := hargs 0
  have h1 : s.naturals 0 = args 1 := hargs 1
  have h2 : s.naturals 1 = args 2 := hargs 2
  by_cases hz : args 0 = 0
  all_goals constructor <;>
    simp [runFrom, transition, selectProgram, hpc, hs, h0, h1, h2,
      hbase, hz, naturalOperation]

@[expose] def compareKernel :
    NativeKernel (fun args => if args 0 ≤ args 1 then 1 else 0)
      (fun _ => True) (fun _ => 3) where
  program := compareProgram
  arguments := choiceArguments
  baseRegister := 2
  baseValue := 0
  baseFree := by decide
  output := 4
  returnPC := 3
  returnCode := rfl
  native := by decide
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs hbase
    exact compareProgram_evaluate A tape args s hpc hs hargs

@[expose] def selectKernel :
    NativeKernel (fun args => if args 0 = 0 then args 2 else args 1)
      (fun _ => True) (fun _ => 2) where
  program := selectProgram
  arguments := choiceArguments
  baseRegister := 2
  baseValue := 0
  baseFree := by decide
  output := 4
  returnPC := 3
  returnCode := rfl
  native := by decide
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs hbase
    exact ⟨2, le_rfl, selectProgram_evaluate A tape args s hpc hs hargs hbase⟩

#print axioms compareProgram_evaluate
#print axioms selectProgram_evaluate
#print axioms compareKernel
#print axioms selectKernel
end SchurFormal.NativeControl.Compiler
