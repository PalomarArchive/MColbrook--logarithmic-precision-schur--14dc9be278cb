module
public import Schur.NativeCircuitCompilerNodeExecution
public import Schur.NativeFinitePrefixBounds

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem nativeOnly_rename {R N L K R' N' L' K' : ℕ}
    (r : Fin R ↪ Fin R') (v : Fin N ↪ Fin N')
    (l : Fin L ↪ Fin L') (c : Fin K ↪ Fin K')
    (instruction : Instruction R N L K) (h : NativeOnly instruction) :
    NativeOnly (renameInstruction r v l c instruction) := by
  cases instruction <;> simp_all [NativeOnly,renameInstruction]

theorem blockBody_native {shape : ProgramShape} (b : FiniteBlock shape)
    (hpure : ∀pc,NativeOnly (b.source.code pc))
    (pc : Fin (b.source.extraLabels+1)) : NativeOnly (blockBody b pc) := by
  unfold blockBody
  split
  · trivial
  · exact nativeOnly_rename b.reals b.naturals b.labels b.literals _ (hpure pc)

theorem linkedCode_native {shape : ProgramShape}
    (fallback : Fin (shape.extraLabels+1) → ShapeCode shape)
    (blocks : List (FiniteBlock shape))
    (hfallback : ∀pc,NativeOnly (fallback pc))
    (hpure : ∀b∈blocks,∀pc,NativeOnly (b.source.code pc))
    (pc : Fin (shape.extraLabels+1)) :
    NativeOnly (linkedCode (s := shape) fallback blocks pc) := by
  induction blocks with
  | nil => exact hfallback pc
  | cons b bs ih =>
    have hb:=hpure b (by simp)
    have hbs : ∀c∈bs,∀pc,NativeOnly (c.source.code pc):=
      fun c hc=>hpure c (by simp [hc])
    cases hi:inverseLabel b.labels pc with
    | none =>
      simpa only [linkedCode,blockCodeAt,hi,Option.map_none,Option.getD_none] using ih hbs
    | some j =>
      simpa only [linkedCode,blockCodeAt,hi,Option.map_some,Option.getD_some] using
        blockBody_native b hb j

theorem inputProgram_native (i : Fin 3) (pc) : NativeOnly ((inputProgram i).code pc) := by
  simp only [inputProgram]
  split <;> trivial

theorem literalProgram_native (k : ℕ) (pc) : NativeOnly ((literalProgram k).code pc) := by
  simp only [literalProgram]
  split <;> trivial

theorem binaryProgram_native
    {v₁ v₂ : (Fin 3 → ℕ) → ℕ} {s₁ s₂ : (Fin 3 → ℕ) → Prop}
    {c₁ c₂ : (Fin 3 → ℕ) → ℕ}
    (p : Evaluator v₁ s₁ c₁) (q : Evaluator v₂ s₂ c₂) (op : NaturalOperation)
    (hp : ∀pc,NativeOnly (p.program.code pc)) (hq : ∀pc,NativeOnly (q.program.code pc))
    (pc) : NativeOnly ((binaryProgram p q op).code pc) := by
  apply linkedCode_native (shape := binaryShape p.program q.program)
  · intro i
    unfold binaryFallback
    split <;> trivial
  · intro b hb
    simp at hb
    rcases hb with rfl | rfl
    · exact hp
    · exact hq

theorem kernelProgram_native
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}
    (K : NativeKernel value safe bound) (pc) :
    NativeOnly ((kernelProgram K).code pc) := by
  apply linkedCode_native (shape := kernelShape K)
  · intro i
    unfold kernelFallback
    split
    · unfold kernelPrefixCode
      split <;> trivial
    · split <;> (try trivial)
      split <;> trivial
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact K.native

theorem fixedPowerEvaluator_native (k : ℕ) :
    ∀pc,NativeOnly ((fixedPowerEvaluator k).program.code pc) := by
  induction k with
  | zero => exact literalProgram_native 1
  | succ k ih =>
    exact binaryProgram_native (inputEvaluator 0) (fixedPowerEvaluator k) .mul
      (inputProgram_native 0) ih

theorem nodeProgram_native
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}
    (B : ℕ) (ev : Evaluator value safe bound) (sources : Fin 3 → Fin B) (dst : Fin B)
    (hev : ∀pc,NativeOnly (ev.program.code pc)) (pc) :
    NativeOnly ((nodeProgram B ev sources dst).code pc) := by
  apply linkedCode_native (shape := nodeShape B ev)
  · intro i
    unfold nodeFallback
    split
    · unfold nodePrefixCode
      split <;> trivial
    · split <;> trivial
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hev

#print axioms nativeOnly_rename
#print axioms blockBody_native
#print axioms linkedCode_native
#print axioms inputProgram_native
#print axioms literalProgram_native
#print axioms binaryProgram_native
#print axioms kernelProgram_native
#print axioms fixedPowerEvaluator_native
#print axioms nodeProgram_native
end SchurFormal.NativeControl.Compiler
