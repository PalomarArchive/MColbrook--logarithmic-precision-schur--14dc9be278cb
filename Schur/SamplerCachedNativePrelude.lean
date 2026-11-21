module

public import Schur.SamplerCachedControl

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance cachedNativePreludeLinked_reals :
    NeZero (linkedProgram entryShape entryConstants cachedEntryFallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

theorem cached_native_prelude {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (m ell : ℕ)
    (hpc : s.pc = 60) (hs : s.status = .running)
    (hm : s.naturals 3 = m) (hm20 : s.naturals 20 = m)
    (hell : s.naturals 22 = ell) (hz : s.naturals 17 = 0) (ho : s.naturals 16 = 1) :
    let d := m-ell+1
    let t := runFrom cachedEntryProgram A tape s (3*m+3*d+18)
    t.pc = 90 ∧ t.status = .running ∧ t.precision = s.precision ∧
      t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
      t.naturals 26 = 2^d ∧ t.naturals 27 = 2^m-2^d ∧
      (∀ r : Fin 32, 8 ≤ r.val → t.reals r = s.reals r) ∧
      (∀ r : Fin 32, 15 ≤ r.val → r.val ≤ 23 → t.naturals r = s.naturals r) := by
  let d := m-ell+1
  have he := entry_powerM_call cachedEntryFallback A tape s m hpc hs hm
  let f := runFrom cachedEntryProgram A tape s (3*m+5)
  have fpc : f.pc = 67 := he.2.1
  have fs : f.status = .running := he.1.status
  have fz : f.naturals 17 = 0 := (he.1.naturals 17 (by decide)).trans hz
  have fo : f.naturals 16 = 1 := (he.1.naturals 16 (by decide)).trans ho
  have fm : f.naturals 20 = m := (he.1.naturals 20 (by decide)).trans hm20
  have fe : f.naturals 22 = ell := (he.1.naturals 22 (by decide)).trans hell
  let q := cachedPowerMiddle f
  have qm : q.naturals 3 = d := by simp [q, cachedPowerMiddle, fm, fe, d]
  have qP : q.naturals 24 = 2^m := by
    simpa [q, cachedPowerMiddle, f, cachedEntryProgram] using he.2.2
  have qN (r : Fin 32) (hlo : 15 ≤ r.val) (hhi : r.val ≤ 23) :
      q.naturals r = s.naturals r := by
    have h3 : r ≠ 3 := by intro h; subst r; norm_num at hlo
    have h24 : r ≠ 24 := by intro h; subst r; norm_num at hhi
    have h25 : r ≠ 25 := by intro h; subst r; norm_num at hhi
    have h := he.1.naturals r hlo
    simpa [q, cachedPowerMiddle, h3, h24, h25, f, cachedEntryProgram] using h
  have hD := entry_powerD_call cachedEntryFallback A tape q d rfl fs qm
  let g := runFrom cachedEntryProgram A tape q (3*d+5)
  have gpc : g.pc = 87 := hD.2.1
  have gs : g.status = .running := hD.1.status
  have gp : g.precision = s.precision := hD.1.precision.trans he.1.precision
  have gm : g.memory = s.memory := hD.1.memory.trans he.1.memory
  have gb : g.usedBits = s.usedBits := hD.1.usedBits.trans he.1.usedBits
  have gz : g.naturals 17 = 0 :=
    (hD.1.naturals 17 (by decide)).trans ((qN 17 (by decide) (by decide)).trans hz)
  have gP : g.naturals 24 = 2^m := (hD.1.naturals 24 (by decide)).trans qP
  have glower : (cachedBounds g).naturals 26 = 2^d := by
    simpa [cachedBounds, g, cachedEntryProgram] using hD.2.2
  have gpow : g.naturals 5 = 2^d := by
    simpa [g, cachedEntryProgram] using hD.2.2
  have gupper : (cachedBounds g).naturals 27 = 2^m-2^d := by
    change g.naturals 24-g.naturals 5 = _
    rw [gP, gpow]
  have gR (r : Fin 32) (hr : 8 ≤ r.val) :
      (cachedBounds g).reals r = s.reals r :=
    (hD.1.reals r hr).trans (he.1.reals r hr)
  have gN (r : Fin 32) (hlo : 15 ≤ r.val) (hhi : r.val ≤ 23) :
      (cachedBounds g).naturals r = s.naturals r := by
    have h26 : r ≠ 26 := by intro h; subst r; norm_num at hhi
    have h27 : r ≠ 27 := by intro h; subst r; norm_num at hhi
    have h := (hD.1.naturals r hlo).trans (qN r hlo hhi)
    simpa [cachedBounds, h26, h27, g, cachedEntryProgram] using h
  change (runFrom cachedEntryProgram A tape s (3*m+3*d+18)).pc = 90 ∧ _
  rw [show 3*m+3*d+18 = (3*m+5)+(5+((3*d+5)+3)) by omega,
    runFrom_add, runFrom_add, cached_power_middle_steps A tape f fpc fs fz fo,
    runFrom_add, cached_bounds_steps A tape g gpc gs gz]
  exact ⟨rfl, gs, gp, gm, gb, glower, gupper, gR, gN⟩

end SchurFormal.SamplerEntryVM
