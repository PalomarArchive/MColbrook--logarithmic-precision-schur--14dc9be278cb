module

public import Schur.SamplerEntryLinking
public import Schur.ScalarSubroutineCall

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
open SchurFormal.SamplerLogVM SchurFormal.SamplerAtanVM SchurFormal.SamplerTrigVM

local instance entryLinked_reals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

local instance entryLinked_literals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).literals :=
  ⟨by change (5 : ℕ) ≠ 0; decide⟩
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

abbrev EntryState (fallback : Fin 411 → ShapeCode entryShape) :=
  MachineState (linkedProgram entryShape entryConstants fallback entryBlocks)

structure EntryScalarFrame (fallback : Fin 411 → ShapeCode entryShape)
    (s t : EntryState fallback) : Prop where
  status : t.status = .running
  memory : t.memory = s.memory
  precision : t.precision = s.precision
  usedBits : t.usedBits = s.usedBits
  reals : ∀ r, 8 ≤ r.val → t.reals r = s.reals r
  naturals : ∀ r, 15 ≤ r.val → t.naturals r = s.naturals r

theorem entry_scalar_transfer {P : Program}
    (fallback : Fin 411 → ShapeCode entryShape)
    (e : SubroutineEmbedding P (linkedProgram entryShape entryConstants fallback entryBlocks))
    (hR : P.realRegisters ≤ 8) (hN : P.extraNaturals + 3 ≤ 15)
    (hr : ∀ i, (e.reals i).val = i.val)
    (hn : ∀ i, (e.naturals i).val = i.val)
    (ret : Fin (P.extraLabels + 1)) (base : Fin (P.extraNaturals + 3))
    (hhalt : P.code ret = .halt base)
    (ha : ∀ pc, pc ≠ ret → e.active pc)
    (hpure : ∀ pc, ScalarOnly (P.code pc))
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (steps : ℕ)
    (hpc : s.pc = e.labels 0)
    (hfinish :
      let u := projectState e.toRegisterEmbedding 0 s
      (runFrom P A tape u steps).pc = ret ∧
        (runFrom P A tape u steps).status = .running) :
    let u := projectState e.toRegisterEmbedding 0 s
    let src := runFrom P A tape u steps
    let dst := runFrom _ A tape s steps
    EntryScalarFrame fallback s dst ∧ dst.pc = e.labels ret ∧
      (∀ i, dst.reals (e.reals i) = src.reals i) ∧
      (∀ i, dst.naturals (e.naturals i) = src.naturals i) := by
  have h := scalar_subroutine_call e ret base hhalt ha hpure A tape s steps hpc hfinish
  dsimp only at h ⊢
  have houtR (r : Fin 32) (h8 : 8 ≤ r.val) : ∀ i, e.reals i ≠ r := by
    intro i hi
    have hv := congrArg Fin.val hi
    rw [hr i] at hv
    have hb := i.isLt
    omega
  have houtN (r : Fin 32) (h15 : 15 ≤ r.val) : ∀ i, e.naturals i ≠ r := by
    intro i hi
    have hv := congrArg Fin.val hi
    rw [hn i] at hv
    have hb := i.isLt
    omega
  exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun r hr8 => h.2.2.2.2.2.2.2.1 r (houtR r hr8),
    fun r hr15 => h.2.2.2.2.2.2.2.2 r (houtN r hr15)⟩,
    h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem logProgram_scalarOnly : ∀ pc, ScalarOnly (logProgram.code pc) := by decide
theorem atanProgram_scalarOnly : ∀ pc, ScalarOnly (atanProgram.code pc) := by decide
theorem trigProgram_scalarOnly : ∀ pc, ScalarOnly (trigProgram.code pc) := by decide

theorem entry_logV_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b J : ℕ) (hb : 2 ≤ b) (v : ℝ)
    (hpc : s.pc = 130) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J)
    (hv : realValue (s.reals 5) = v) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (hscaled : roundingUnit b * ((J : ℝ) + 1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom _ A tape s (11*J+15)
    EntryScalarFrame fallback s t ∧ t.pc = 156 ∧
      realValue (t.reals 2) = samplerReducedLog b J v := by
  let e := entryLogVEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huV : realValue (u.reals 5) = v := hv
  have he := log_evaluate_entry A tape u b hb J v
    huPc huS huP huJ huV hv1 hv2 hscaled
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    26 0 (log_code_outside 26 (Or.inr (by decide)))
    (fun _ h => h) logProgram_scalarOnly A tape s (11*J+15) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (congrArg realValue (hf.2.2.1 2)).trans he.2.2⟩

theorem entry_logTwo_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b J : ℕ) (hb : 2 ≤ b) (v : ℝ)
    (hpc : s.pc = 160) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J)
    (hv : realValue (s.reals 5) = v) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (hscaled : roundingUnit b * ((J : ℝ) + 1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom _ A tape s (11*J+15)
    EntryScalarFrame fallback s t ∧ t.pc = 186 ∧
      realValue (t.reals 2) = samplerReducedLog b J v := by
  let e := entryLogTwoEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huV : realValue (u.reals 5) = v := hv
  have he := log_evaluate_entry A tape u b hb J v
    huPc huS huP huJ huV hv1 hv2 hscaled
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    26 0 (log_code_outside 26 (Or.inr (by decide)))
    (fun _ h => h) logProgram_scalarOnly A tape s (11*J+15) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (congrArg realValue (hf.2.2.1 2)).trans he.2.2⟩


theorem entry_atanFive_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b J : ℕ) (hb : 2 ≤ b) (hJ32 : 32 ≤ J)
    (hpc : s.pc = 200) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J)
    (hd : s.naturals 7 = 5)
    (hscaled : roundingUnit b * ((J : ℝ) + 1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom _ A tape s (11*J+14)
    EntryScalarFrame fallback s t ∧ t.pc = 226 ∧
      realValue (t.reals 2) = samplerAtanReciprocal b J 5 := by
  let e := entryAtanFiveEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huD : u.naturals 7 = 5 := hd
  have he := atan_evaluate_entry A tape u b hb J 5 hJ32 (by simp)
    huPc huS huP huJ huD hscaled
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    26 0 (atan_code_outside 26 (Or.inr (by decide)))
    (fun _ h => h) atanProgram_scalarOnly A tape s (11*J+14) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (congrArg realValue (hf.2.2.1 2)).trans he.2.2⟩

theorem entry_atan239_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b J : ℕ) (hb : 2 ≤ b) (hJ32 : 32 ≤ J)
    (hpc : s.pc = 230) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J)
    (hd : s.naturals 7 = 239)
    (hscaled : roundingUnit b * ((J : ℝ) + 1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom _ A tape s (11*J+14)
    EntryScalarFrame fallback s t ∧ t.pc = 256 ∧
      realValue (t.reals 2) = samplerAtanReciprocal b J 239 := by
  let e := entryAtan239Embedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huD : u.naturals 7 = 239 := hd
  have he := atan_evaluate_entry A tape u b hb J 239 hJ32 (by simp)
    huPc huS huP huJ huD hscaled
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    26 0 (atan_code_outside 26 (Or.inr (by decide)))
    (fun _ h => h) atanProgram_scalarOnly A tape s (11*J+14) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (congrArg realValue (hf.2.2.1 2)).trans he.2.2⟩

theorem entry_cos_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b J : ℕ) (hb : 2 ≤ b) (hJpos : 1 ≤ J) (x : ℝ)
    (hpc : s.pc = 270) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J)
    (ho : s.naturals 7 = 0) (hx : realValue (s.reals 6) = x)
    (hscaled : roundingUnit b * ((J : ℝ) + 1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom _ A tape s (12*(J-1)+15)
    EntryScalarFrame fallback s t ∧ t.pc = 298 ∧
      realValue (t.reals 2) = samplerRoundedTrig b J x 0 := by
  let e := entryCosEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huO : u.naturals 7 = 0 := ho
  have huX : realValue (u.reals 6) = x := hx
  have he := trig_evaluate_entry A tape u b hb J 0 hJpos (by decide) x
    huPc huS huP huJ huO huX hscaled
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    28 0 (trig_code_outside 28 (Or.inr (by decide)))
    (fun _ h => h) trigProgram_scalarOnly A tape s (12*(J-1)+15) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (congrArg realValue (hf.2.2.1 2)).trans he.2.2⟩

theorem entry_sin_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : EntryState fallback) (b J : ℕ) (hb : 2 ≤ b) (hJpos : 1 ≤ J) (x : ℝ)
    (hpc : s.pc = 310) (hs : s.status = .running)
    (hp : s.precision = some b) (hJ : s.naturals 4 = J)
    (ho : s.naturals 7 = 1) (hx : realValue (s.reals 6) = x)
    (hscaled : roundingUnit b * ((J : ℝ) + 1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom _ A tape s (12*(J-1)+15)
    EntryScalarFrame fallback s t ∧ t.pc = 338 ∧
      realValue (t.reals 2) = samplerRoundedTrig b J x 1 := by
  let e := entrySinEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huO : u.naturals 7 = 1 := ho
  have huX : realValue (u.reals 6) = x := hx
  have he := trig_evaluate_entry A tape u b hb J 1 hJpos (by decide) x
    huPc huS huP huJ huO huX hscaled
  have hf := entry_scalar_transfer fallback e (by decide) (by decide)
    (by intro i; change 0+i.val=i.val; omega)
    (by intro i; change 0+i.val=i.val; omega)
    28 0 (trig_code_outside 28 (Or.inr (by decide)))
    (fun _ h => h) trigProgram_scalarOnly A tape s (12*(J-1)+15) hpc
    ⟨he.1, he.2.1⟩
  exact ⟨hf.1, hf.2.1, (congrArg realValue (hf.2.2.1 2)).trans he.2.2⟩

end SchurFormal.SamplerEntryVM
