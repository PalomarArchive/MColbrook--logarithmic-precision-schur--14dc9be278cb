module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Fintype.Pi

/-!
# Finite operational statement model

This is a specification, not a proof of the Schur algorithm.
The finite-register design follows the IE-08 statement infrastructure in
Townsend's OpenProblemsInNLA repository. The present definitions add a separate
confidence request and a unit instruction count. The target requires bounded
natural control words. This is a proof obligation on the program witness,
not a restriction enforced by MachineState.
No Gaussian, eigenvalue, sign-function or exact matrix-input oracle is available.

The concrete primitive rounds half ties upward. The manuscript's relative-error
model permits this rule. It is not claimed to reproduce ties-to-even output.
-/

public section

namespace SchurFormal

/-- A finite binary significand and an unrestricted binary scale. -/
structure BinaryFloat where
  significand : ℤ
  scale : ℤ
  deriving DecidableEq

@[expose] def floatZero : BinaryFloat := ⟨0, 0⟩

/-- The exact real number represented by a stored component. -/
@[expose] noncomputable def realValue (x : BinaryFloat) : ℝ :=
  (x.significand : ℝ) * (2 : ℝ) ^ x.scale

/-- The selected number of significand bits bounds every stored component. -/
@[expose] def fitsPrecision (b : ℕ) (x : BinaryFloat) : Prop :=
  x.significand.natAbs < 2 ^ b

/-- Fixed binary round-to-nearest semantics, with upward half ties.
The real logarithm specifies the primitive and is not a program instruction. -/
@[expose] noncomputable def roundBits (b : ℕ) (x : ℝ) : BinaryFloat :=
  if x = 0 then floatZero else
    let e := Int.floor (Real.log |x| / Real.log 2) - (b : ℤ) + 1
    let m := Int.floor (x / (2 : ℝ) ^ e + 1 / 2)
    if (2 : ℤ) ^ b ≤ (m.natAbs : ℤ) then ⟨m / 2, e + 1⟩ else ⟨m, e⟩

inductive RealOperation where
  | add | sub | mul | div
  deriving DecidableEq

inductive NaturalOperation where
  | add | sub | mul | div | mod
  deriving DecidableEq

/-- Finite code. All indices into the finite register banks and code are bounded. -/
inductive Instruction (R N L K : ℕ) where
  | literal (dst : Fin R) (literal : Fin K) (next : Fin L)
  | copy (dst src : Fin R) (next : Fin L)
  | arithmetic (op : RealOperation) (dst x y : Fin R) (next : Fin L)
  | squareRoot (dst src : Fin R) (next : Fin L)
  | less (x y : Fin R) (yes no : Fin L)
  | equal (x y : Fin R) (yes no : Fin L)
  | natural (dst : Fin N) (literal : ℕ) (next : Fin L)
  | naturalArithmetic (op : NaturalOperation) (dst x y : Fin N) (next : Fin L)
  | naturalLess (x y : Fin N) (yes no : Fin L)
  | naturalEqual (x y : Fin N) (yes no : Fin L)
  | castNatural (dst : Fin R) (src : Fin N) (next : Fin L)
  | selectPrecision (src : Fin N) (next : Fin L)
  | matrixInput (dst : Fin R) (address : Fin N) (next : Fin L)
  | load (dst : Fin R) (address : Fin N) (next : Fin L)
  | store (address : Fin N) (src : Fin R) (next : Fin L)
  | randomBit (yes no : Fin L)
  | jump (next : Fin L)
  | halt (base : Fin N)

/-- One dimension-independent finite program with rational literals.
Natural registers 0, 1, 2 initially contain n and the two dyadic request exponents. -/
structure Program where
  extraLabels : ℕ
  realRegisters : ℕ
  extraNaturals : ℕ
  literals : ℕ
  constants : Fin literals → ℚ
  code : Fin (extraLabels + 1) →
    Instruction realRegisters (extraNaturals + 3) (extraLabels + 1) literals

inductive RunStatus where
  | running | fault
  | halted (base : ℕ)
  deriving DecidableEq

structure MachineState (P : Program) where
  pc : Fin (P.extraLabels + 1)
  reals : Fin P.realRegisters → BinaryFloat
  naturals : Fin (P.extraNaturals + 3) → ℕ
  memory : ℕ → BinaryFloat
  precision : Option ℕ
  usedBits : ℕ
  status : RunStatus

@[expose] def initialState (P : Program) (n toleranceExponent failureExponent : ℕ) :
    MachineState P where
  pc := 0
  reals := fun _ => floatZero
  naturals := fun i =>
    if i.val = 0 then n else if i.val = 1 then toleranceExponent else
      if i.val = 2 then failureExponent else 0
  memory := fun _ => floatZero
  precision := none
  usedBits := 0
  status := .running

/-- A row-major real/imaginary component. Out-of-range input addresses give zero. -/
@[expose] def inputReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (address : ℕ) : ℝ :=
  if hi : address / 2 / n < n then
    if hj : address / 2 % n < n then
      let z := A ⟨address / 2 / n, hi⟩ ⟨address / 2 % n, hj⟩
      if address % 2 = 0 then z.re else z.im
    else 0
  else 0

@[expose] noncomputable def realOperation (op : RealOperation) (x y : ℝ) : ℝ :=
  match op with
  | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y

@[expose] def naturalOperation (op : NaturalOperation) (x y : ℕ) : ℕ :=
  match op with
  | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y | .mod => x % y

/-- One ordinary finite instruction. Only matrixInput accesses A, and it rounds.
Precision can be selected once. The finite bit tape is read one bit at a time. -/
@[expose] noncomputable def transition {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) : MachineState P := by
  classical
  let fault : MachineState P := { s with status := .fault }
  let saveReal (dst : Fin P.realRegisters) (v : BinaryFloat)
      (next : Fin (P.extraLabels + 1)) : MachineState P :=
    { s with pc := next, reals := Function.update s.reals dst v }
  let saveNatural (dst : Fin (P.extraNaturals + 3)) (v : ℕ)
      (next : Fin (P.extraLabels + 1)) : MachineState P :=
    { s with pc := next, naturals := Function.update s.naturals dst v }
  exact match s.status with
  | .fault | .halted _ => s
  | .running =>
    match P.code s.pc with
    | .literal dst k next =>
      match s.precision with
      | none => fault
      | some b => saveReal dst (roundBits b (P.constants k : ℝ)) next
    | .copy dst src next => saveReal dst (s.reals src) next
    | .arithmetic op dst x y next =>
      match s.precision with
      | none => fault
      | some b =>
        if op = .div ∧ realValue (s.reals y) = 0 then fault else
          saveReal dst (roundBits b
            (realOperation op (realValue (s.reals x)) (realValue (s.reals y)))) next
    | .squareRoot dst src next =>
      match s.precision with
      | none => fault
      | some b =>
        if realValue (s.reals src) < 0 then fault else
          saveReal dst (roundBits b (Real.sqrt (realValue (s.reals src)))) next
    | .less x y yes no =>
      { s with pc := if realValue (s.reals x) < realValue (s.reals y) then yes else no }
    | .equal x y yes no =>
      { s with pc := if realValue (s.reals x) = realValue (s.reals y) then yes else no }
    | .natural dst v next => saveNatural dst v next
    | .naturalArithmetic op dst x y next =>
      if (op = .div ∨ op = .mod) ∧ s.naturals y = 0 then fault else
        saveNatural dst (naturalOperation op (s.naturals x) (s.naturals y)) next
    | .naturalLess x y yes no =>
      { s with pc := if s.naturals x < s.naturals y then yes else no }
    | .naturalEqual x y yes no =>
      { s with pc := if s.naturals x = s.naturals y then yes else no }
    | .castNatural dst src next =>
      match s.precision with
      | none => fault
      | some b => saveReal dst (roundBits b (s.naturals src : ℝ)) next
    | .selectPrecision src next =>
      if s.precision.isSome ∨ s.naturals src < 2 then fault else
        { s with pc := next, precision := some (s.naturals src) }
    | .matrixInput dst address next =>
      match s.precision with
      | none => fault
      | some b => saveReal dst (roundBits b (inputReal A (s.naturals address))) next
    | .load dst address next => saveReal dst (s.memory (s.naturals address)) next
    | .store address src next =>
      { s with pc := next, memory := Function.update s.memory (s.naturals address) (s.reals src) }
    | .randomBit yes no =>
      if h : s.usedBits < cap then
        { s with pc := if tape ⟨s.usedBits, h⟩ then yes else no, usedBits := s.usedBits + 1 }
      else fault
    | .jump next => { s with pc := next }
    | .halt base => { s with status := .halted (s.naturals base) }

@[expose] noncomputable def execution {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool) :
    ℕ → MachineState P
  | 0 => initialState P n kδ kp
  | t + 1 => transition P A tape (execution P A kδ kp tape t)

/-- Each running instruction costs one, including every real primitive and random bit.
This is a unit-operation count, not a bit-complexity claim. -/
@[expose] def instructionCost {P : Program} (s : MachineState P) : ℕ :=
  match s.status with | .running => 1 | _ => 0

@[expose] noncomputable def executionCost {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool) (steps : ℕ) : ℕ :=
  ∑ t ∈ Finset.range steps, instructionCost (execution P A kδ kp tape t)

@[expose] noncomputable def dyadicValue (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℤ))

/-- Exact external controls undershoot the real request by less than a factor two. -/
@[expose] noncomputable def RequestEncoding (request : ℝ) (k : ℕ) : Prop :=
  request / 2 < dyadicValue k ∧ dyadicValue k ≤ request

@[expose] noncomputable def euclideanNorm {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (x i))

/-- The induced Euclidean spectral norm of the exact represented matrix. -/
@[expose] noncomputable def spectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℂ, euclideanNorm x ≤ 1 ∧
    r = euclideanNorm (fun i => ∑ j, A i j * x j)}

@[expose] def UpperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, j < i → T i j = 0

/-- Four consecutive real components store Q and T at each matrix position. -/
@[expose] noncomputable def representedOutput {n : ℕ} {P : Program} (s : MachineState P) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  let base := match s.status with | .halted b => b | _ => 0
  let component := fun (i j : Fin n) offset =>
    realValue (s.memory (base + 4 * (n * i.val + j.val) + offset))
  (fun i j => ⟨component i j 0, component i j 1⟩,
   fun i j => ⟨component i j 2, component i j 3⟩)

@[expose] noncomputable def logarithmicScale (n : ℕ) (δ p : ℝ) : ℝ :=
  Real.log ((n : ℝ) / (δ * p))

@[expose] noncomputable def operationCap (C : ℝ) (n : ℕ) (δ p : ℝ) : ℕ :=
  Nat.floor (C * (n : ℝ) ^ 3 * logarithmicScale n δ p ^ 2)

/-- All-path termination, fixed precision and exact structural triangularity.
Natural control registers are also restricted to logarithmically many bits. -/
@[expose] noncomputable def RunWithinBounds {n : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp budget : ℕ)
    (wordCap : ℝ) (tape : Fin budget → Bool) : Prop :=
  let final := execution P A kδ kp tape budget
  (∃ base, final.status = .halted base) ∧
  (∃ b : ℕ, 2 ≤ b ∧ final.precision = some b ∧ (b : ℝ) ≤ wordCap) ∧
  executionCost P A kδ kp tape budget ≤ budget ∧
  (∀ t, t ≤ budget →
    (∀ i, (((execution P A kδ kp tape t).naturals i).bits.length : ℝ) ≤ wordCap) ∧
    ∀ b, (execution P A kδ kp tape t).precision = some b →
      (∀ i, fitsPrecision b ((execution P A kδ kp tape t).reals i)) ∧
      ∀ address, fitsPrecision b ((execution P A kδ kp tape t).memory address)) ∧
  UpperTriangular (representedOutput (n := n) final).2

/-- Both spectral-norm estimates hold on the same bit tape against original A. -/
@[expose] noncomputable def GoodOutput {n : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp budget : ℕ)
    (δ : ℝ) (tape : Fin budget → Bool) : Prop :=
  let result := representedOutput (n := n) (execution P A kδ kp tape budget)
  spectralNorm (A - result.1 * result.2 * result.1.conjTranspose) ≤ δ ∧
    spectralNorm (result.1.conjTranspose * result.1 - 1) ≤ δ

@[expose] noncomputable def successProbability {n : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp budget : ℕ) (δ : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (GoodOutput P A kδ kp budget δ)).card : ℝ) /
    (Fintype.card (Fin budget → Bool) : ℝ)

/-- The concrete rounding semantics must satisfy the manuscript's primitive model. -/
@[expose] noncomputable def PrimitiveRoundingCorrect : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ,
    fitsPrecision b (roundBits b x) ∧
      |realValue (roundBits b x) - x| ≤ (2 : ℝ) ^ (-(b : ℤ)) * |x|

@[expose] noncomputable def RequestCoverage : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 / 2 → ∃ k : ℕ, RequestEncoding x k

/-- Full advertised target. The program and constant precede every input.
The exponent is exactly two, success is at least 1-p, and no spectral promise is made.
The bounded-control requirement is an additional implementation obligation.
No proof of this proposition is supplied by defining it. -/
@[expose] noncomputable def MainTheorem : Prop :=
  PrimitiveRoundingCorrect ∧ RequestCoverage ∧
  ∃ P : Program, ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n →
    ∀ δ p : ℝ, 0 < δ → δ < 1 / 2 → 0 < p → p < 1 / 2 →
    ∀ kδ kp : ℕ, RequestEncoding δ kδ → RequestEncoding p kp →
    ∀ A : Matrix (Fin n) (Fin n) ℂ, spectralNorm A ≤ 1 →
      let budget := operationCap C n δ p
      (∀ tape : Fin budget → Bool,
        RunWithinBounds P A kδ kp budget (C * logarithmicScale n δ p) tape) ∧
      successProbability P A kδ kp budget δ ≥ 1 - p

/-! Comparator statement hole only. Solution never imports this module. -/

theorem main_result : MainTheorem := by
  sorry

end SchurFormal
