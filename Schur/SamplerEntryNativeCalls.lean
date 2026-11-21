module

public import Schur.SamplerEntryScalarCalls

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational SchurFormal.PowerTwoVM SchurFormal.SamplerBinadeVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance entryNativeLinked_reals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

theorem powerProgram_scalarOnly : ∀ pc, ScalarOnly (powerProgram.code pc) := by decide
theorem binadeProgram_scalarOnly : ∀ pc, ScalarOnly (binadeProgram.code pc) := by decide

theorem entry_powerM_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (width : ℕ)
    (hpc : s.pc = 60) (hs : s.status = .running)
    (hm : s.naturals 3 = width) :
    let t := runFrom _ A tape s (3*width+5)
    EntryScalarFrame fallback s t ∧ t.pc = 67 ∧ t.naturals 5 = 2^width := by
  let e := entryPowerMEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have upc : u.pc = 0 := rfl
  have us : u.status = .running := hs
  have um : u.naturals 3 = width := hm
  have he := power_evaluate_entry A tape u width upc us um
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; exact Fin.elim0 i)
    (by intro i; change 0+i.val=i.val; omega)
    7 5 rfl (fun _ h => h) powerProgram_scalarOnly A tape s (3*width+5) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (hf.2.2.2 5).trans he.2.2⟩

theorem entry_powerD_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (width : ℕ)
    (hpc : s.pc = 80) (hs : s.status = .running)
    (hm : s.naturals 3 = width) :
    let t := runFrom _ A tape s (3*width+5)
    EntryScalarFrame fallback s t ∧ t.pc = 87 ∧ t.naturals 5 = 2^width := by
  let e := entryPowerDEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have upc : u.pc = 0 := rfl
  have us : u.status = .running := hs
  have um : u.naturals 3 = width := hm
  have he := power_evaluate_entry A tape u width upc us um
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; exact Fin.elim0 i)
    (by intro i; change 0+i.val=i.val; omega)
    7 5 rfl (fun _ h => h) powerProgram_scalarOnly A tape s (3*width+5) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (hf.2.2.2 5).trans he.2.2⟩

theorem entry_binade_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b j m : ℕ) (hb : 2 ≤ b)
    (hjpos : 0 < j) (hj : j < 2^m) (hmb : m ≤ b)
    (hpc : s.pc = 100) (hs : s.status = .running) (hp : s.precision = some b)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m) :
    let t := runFrom _ A tape s (4*Nat.log2 j+17)
    EntryScalarFrame fallback s t ∧ t.pc = 121 ∧
      t.naturals 5 = Nat.log2 j ∧
      realValue (t.reals 0) = samplerWordReduced j (Nat.log2 j) ∧
      realValue (t.reals 2) = ((samplerWordExponent (Nat.log2 j) m : ℤ) : ℝ) := by
  let e := entryBinadeEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have upc : u.pc = 0 := rfl
  have us : u.status = .running := hs
  have up : u.precision = some b := hp
  have uj : u.naturals 11 = j := hjreg
  have um : u.naturals 12 = m := hmreg
  have he := binade_evaluate_entry A tape u b hb j m hjpos hj hmb upc us up uj um
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    21 0 (binade_code_outside 21 (Or.inr (by decide)))
    (fun _ h => h) binadeProgram_scalarOnly A tape s (4*Nat.log2 j+17) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (hf.2.2.2 5).trans he.2.2.2.2.2.1,
    (congrArg realValue (hf.2.2.1 0)).trans he.2.2.2.2.2.2.1,
    (congrArg realValue (hf.2.2.1 2)).trans he.2.2.2.2.2.2.2⟩

end SchurFormal.SamplerEntryVM
