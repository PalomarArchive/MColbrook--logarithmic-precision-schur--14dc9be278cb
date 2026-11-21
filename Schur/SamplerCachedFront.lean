module

public import Schur.SamplerCachedNativePrelude

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational SchurFormal.RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def cachedEntryResult (s : MachineState cachedEntryProgram) : Option ℂ :=
  if s.naturals 23 = 0 then some ⟨realValue (s.reals 26), realValue (s.reals 27)⟩ else none

theorem samplerWordEntry_integer_guards (b J ell m j1 j2 : ℕ)
    (hell : 1 ≤ ell) (hem : ell ≤ m) (hj1 : j1 < 2^m) (hj2 : j2 < 2^m) :
    samplerWordEntry b J ell m j1 j2 =
      if j1 < 2^(m-ell+1) then none else
      if 2^m-2^(m-ell+1) < j1 then none else
      if 0 < -samplerRangeLog b J (samplerWordReduced j1 (Nat.log2 j1))
          (samplerWordExponent (Nat.log2 j1) m) then
        some (samplerFiniteEntry b J (samplerWordReduced j1 (Nat.log2 j1))
          (samplerWordExponent (Nat.log2 j1) m) (samplerEndpoint m j2))
      else none := by
  have hc := and_congr (samplerEndpoint_lower_cutoff_iff m ell j1 hem)
    (samplerEndpoint_upper_cutoff_iff m ell j1 hell hem)
  unfold samplerWordEntry
  simp only [ite_eq_left (And.intro hj1 hj2), hc]
  by_cases hlo : j1 < 2^(m-ell+1)
  · simp [hlo, not_le.mpr hlo]
  · have hlo' : 2^(m-ell+1) ≤ j1 := Nat.le_of_not_gt hlo
    by_cases hhi : 2^m-2^(m-ell+1) < j1
    · simp [hlo, hhi, not_le.mpr hhi]
    · have hhi' : j1 ≤ 2^m-2^(m-ell+1) := Nat.le_of_not_gt hhi
      simp [hlo, hhi, hlo', hhi']

theorem cached_entry_front {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m ell b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 20 = m) (hell : s.naturals 22 = ell)
    (hused : s.usedBits = start) (hcap : start+2*m ≤ cap)
    (hb : 2 ≤ b) (hmb : m ≤ b) :
    let d := m-ell+1
    let t := runFrom cachedEntryProgram A tape s (13*m+3*d+59)
    t.pc = 90 ∧ t.status = .running ∧ t.precision = some b ∧
      t.memory = s.memory ∧ t.usedBits = start+2*m ∧
      t.naturals 18 = readWord tape start m ∧
      t.naturals 19 = readWord tape (start+m) m ∧ t.naturals 20 = m ∧
      t.naturals 21 = s.naturals 21 ∧ t.naturals 17 = 0 ∧ t.naturals 23 = 0 ∧
      t.naturals 26 = 2^d ∧ t.naturals 27 = 2^m-2^d ∧
      realValue (t.reals 9) = samplerEndpoint m (readWord tape (start+m) m) ∧
      t.reals 13 = s.reals 13 ∧ t.reals 22 = s.reals 22 := by
  let d := m-ell+1
  have hw := cached_word_prefix A tape s start m b hpc hs hp hm hused hcap hb hmb
  dsimp only at hw
  obtain ⟨wpc, ws, wb, wp, wm, w18, w19, w8, w9, w3, wz, wo, wf, w20, w21, w22,
    w13, wpi, w26, w27⟩ := hw
  let w := runFrom cachedEntryProgram A tape s (10*m+41)
  have wm20 : w.naturals 20 = m := w20.trans hm
  have well : w.naturals 22 = ell := w22.trans hell
  have he := cached_native_prelude A tape w m ell wpc ws w3 wm20 well wz wo
  dsimp only at he
  obtain ⟨tpc, ts, tp, tm, tb, tlo, thi, tR, tN⟩ := he
  have t18 := (tN 18 (by decide) (by decide)).trans w18
  have t19 := (tN 19 (by decide) (by decide)).trans w19
  have t20 := (tN 20 (by decide) (by decide)).trans wm20
  have t21 := (tN 21 (by decide) (by decide)).trans w21
  have tz := (tN 17 (by decide) (by decide)).trans wz
  have tf := (tN 23 (by decide) (by decide)).trans wf
  have tu := (congrArg realValue (tR 9 (by decide))).trans w9
  have tl2 := (tR 13 (by decide)).trans w13
  have tpi := (tR 22 (by decide)).trans wpi
  change (runFrom cachedEntryProgram A tape s (13*m+3*d+59)).pc = 90 ∧ _
  rw [show 13*m+3*d+59 = (10*m+41)+(3*m+3*d+18) by omega, runFrom_add]
  exact ⟨tpc, ts, tp.trans wp, tm.trans wm, tb.trans wb, t18, t19, t20, t21, tz, tf,
    tlo, thi, tu, tl2, tpi⟩

end SchurFormal.SamplerEntryVM
