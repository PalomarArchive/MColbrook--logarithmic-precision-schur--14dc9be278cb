module

public import Schur.SamplerCachedControl

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance cachedLogLinked_reals :
    NeZero (linkedProgram entryShape entryConstants cachedEntryFallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

theorem cached_logarithm_evaluate {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J j m : ℕ) (hb : 2 ≤ b)
    (hjpos : 0 < j) (hj : j < 2^m) (hmb : m ≤ b)
    (hpc : s.pc = 100) (hs : s.status = .running) (hp : s.precision = some b)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m)
    (hz : s.naturals 17 = 0) (hJ : s.naturals 21 = J)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60) :
    let t := runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+39)
    t.pc = 188 ∧ t.status = .running ∧ t.precision = some b ∧
      t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
      realValue (t.reals 11) = ((samplerWordExponent (Nat.log2 j) m : ℤ) : ℝ) ∧
      realValue (t.reals 12) = samplerReducedLog b J (samplerWordReduced j (Nat.log2 j)) ∧
      t.reals 9 = s.reals 9 ∧ t.reals 13 = s.reals 13 ∧ t.reals 22 = s.reals 22 ∧
      (∀ r : Fin 32, 15 ≤ r.val → t.naturals r = s.naturals r) := by
  have he := entry_binade_call cachedEntryFallback A tape s b j m hb hjpos hj hmb
    hpc hs hp hjreg hmreg
  let f := runFrom cachedEntryProgram A tape s (4*Nat.log2 j+17)
  have fpc : f.pc = 121 := he.2.1
  have fs : f.status = .running := he.1.status
  have fp : f.precision = some b := he.1.precision.trans hp
  have fz : f.naturals 17 = 0 := (he.1.naturals 17 (by decide)).trans hz
  let q := cachedBinadeMiddle f
  have qN (r : Fin 32) (hr : 15 ≤ r.val) : q.naturals r = s.naturals r := by
    have hr4 : r ≠ 4 := by intro h; subst r; norm_num at hr
    have h := he.1.naturals r hr
    simpa [q, cachedBinadeMiddle, hr4, f, cachedEntryProgram] using h
  have qJ : q.naturals 4 = J := by
    have h := (he.1.naturals 21 (by decide)).trans hJ
    simpa [q, cachedBinadeMiddle, f, cachedEntryProgram] using h
  have qV : realValue (q.reals 5) = samplerWordReduced j (Nat.log2 j) := by
    simpa [q, cachedBinadeMiddle, f, cachedEntryProgram] using he.2.2.2.1
  have qE : realValue (q.reals 11) =
      ((samplerWordExponent (Nat.log2 j) m : ℤ) : ℝ) := by
    simpa [q, cachedBinadeMiddle, f, cachedEntryProgram] using he.2.2.2.2
  have q9 : q.reals 9 = s.reals 9 := by
    have h := he.1.reals 9 (by decide)
    simpa [q, cachedBinadeMiddle, f, cachedEntryProgram] using h
  have q13 : q.reals 13 = s.reals 13 := by
    have h := he.1.reals 13 (by decide)
    simpa [q, cachedBinadeMiddle, f, cachedEntryProgram] using h
  have q22 : q.reals 22 = s.reals 22 := by
    have h := he.1.reals 22 (by decide)
    simpa [q, cachedBinadeMiddle, f, cachedEntryProgram] using h
  obtain ⟨hklo, hkhi⟩ := samplerWord_binade j hjpos
  have hv := samplerWordReduced_bounds j (Nat.log2 j) m hj hklo hkhi
  have hl := entry_logV_call cachedEntryFallback A tape q b J hb
    (samplerWordReduced j (Nat.log2 j)) rfl fs fp qJ qV hv.1 hv.2.1.le hscaled
  let g := runFrom cachedEntryProgram A tape q (11*J+15)
  have gpc : g.pc = 156 := hl.2.1
  have gs : g.status = .running := hl.1.status
  have gp : g.precision = some b := hl.1.precision.trans fp
  have gm : g.memory = s.memory := hl.1.memory.trans he.1.memory
  have gb : g.usedBits = s.usedBits := hl.1.usedBits.trans he.1.usedBits
  have gE : realValue (g.reals 11) =
      ((samplerWordExponent (Nat.log2 j) m : ℤ) : ℝ) :=
    (congrArg realValue (hl.1.reals 11 (by decide))).trans qE
  have gL : realValue ((cachedLogMiddle g).reals 12) =
      samplerReducedLog b J (samplerWordReduced j (Nat.log2 j)) := by
    simpa [cachedLogMiddle, g, cachedEntryProgram] using hl.2.2
  have g9 : (cachedLogMiddle g).reals 9 = s.reals 9 :=
    (hl.1.reals 9 (by decide)).trans q9
  have g13 : (cachedLogMiddle g).reals 13 = s.reals 13 :=
    (hl.1.reals 13 (by decide)).trans q13
  have g22 : (cachedLogMiddle g).reals 22 = s.reals 22 :=
    (hl.1.reals 22 (by decide)).trans q22
  have gN (r : Fin 32) (hr : 15 ≤ r.val) :
      (cachedLogMiddle g).naturals r = s.naturals r :=
    (hl.1.naturals r hr).trans (qN r hr)
  change (runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+39)).pc = 188 ∧ _
  rw [show 4*Nat.log2 j+11*J+39 = (4*Nat.log2 j+17)+(5+((11*J+15)+2)) by omega,
    runFrom_add, runFrom_add, cached_binade_middle_steps A tape f fpc fs fz,
    runFrom_add, cached_log_middle_steps A tape g gpc gs]
  exact ⟨rfl, gs, gp, gm, gb, gE, gL, g9, g13, g22, gN⟩

end SchurFormal.SamplerEntryVM
