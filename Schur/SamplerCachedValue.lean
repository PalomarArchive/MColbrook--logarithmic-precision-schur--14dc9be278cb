module

public import Schur.SamplerCachedLogarithm
public import Schur.SamplerCachedPolar

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem cached_value_success {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J j m : ℕ) (hb : 2 ≤ b) (hJpos : 1 ≤ J)
    (hjpos : 0 < j) (hj : j < 2^m) (hmb : m ≤ b) (angular : ℝ)
    (hpc : s.pc = 100) (hs : s.status = .running) (hp : s.precision = some b)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m)
    (hz : s.naturals 17 = 0) (hJ : s.naturals 21 = J)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22) = samplerRoundedPi b J)
    (hu : realValue (s.reals 9) = angular)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60)
    (hpos : 0 < -samplerRangeLog b J (samplerWordReduced j (Nat.log2 j))
      (samplerWordExponent (Nat.log2 j) m)) :
    let t := runFrom cachedEntryProgram A tape s (4*Nat.log2 j+35*J+66)
    t.pc = 410 ∧ t.status = .running ∧ t.precision = some b ∧
      t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
      t.naturals 23 = s.naturals 23 ∧ t.reals 13 = s.reals 13 ∧
      t.reals 22 = s.reals 22 ∧
      (⟨realValue (t.reals 26), realValue (t.reals 27)⟩ : ℂ) =
        samplerFiniteEntry b J (samplerWordReduced j (Nat.log2 j))
          (samplerWordExponent (Nat.log2 j) m) angular := by
  let v := samplerWordReduced j (Nat.log2 j)
  let e := samplerWordExponent (Nat.log2 j) m
  have hl := cached_logarithm_evaluate A tape s b J j m hb hjpos hj hmb
    hpc hs hp hjreg hmreg hz hJ hscaled
  dsimp only at hl
  obtain ⟨tpc, ts, tp, tm, tb, tE, tL, t9, t13, t22, tN⟩ := hl
  let t := runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+39)
  have t2 : realValue (t.reals 13) = samplerReducedLog b J 2 :=
    (congrArg realValue t13).trans h2
  have tpi : realValue (t.reals 22) = samplerRoundedPi b J :=
    (congrArg realValue t22).trans hpi
  have tu : realValue (t.reals 9) = angular := (congrArg realValue t9).trans hu
  have tz : t.naturals 17 = 0 := (tN 17 (by decide)).trans hz
  have tJ : t.naturals 21 = J := (tN 21 (by decide)).trans hJ
  have tf : t.naturals 23 = s.naturals 23 := tN 23 (by decide)
  have hc := cached_range_radius_success A tape t b J hb v e tpc ts tp tE tL t2 hpos
  let q := cachedRadiusSuccess (cachedRangePrefix t b) b
  have qr : realValue (q.reals 17) = samplerRadius b J v e :=
    cached_radius_reference_value t b J hb v e tE tL t2
  have ha := cached_polar_evaluate A tape q b J hb hJpos v angular e
    rfl ts tp tz tJ tpi tu qr hscaled
  dsimp only at ha
  obtain ⟨apc, ast, ap, am, ab, af, a13, a22, av⟩ := ha
  change (runFrom cachedEntryProgram A tape s (4*Nat.log2 j+35*J+66)).pc = 410 ∧ _
  rw [show 4*Nat.log2 j+35*J+66 =
      (4*Nat.log2 j+11*J+39)+(6+(24*J+21)) by omega,
    runFrom_add, runFrom_add, hc]
  exact ⟨apc, ast, ap, am.trans tm, ab.trans tb, af.trans tf,
    a13.trans t13, a22.trans t22, av⟩

theorem cached_range_radius_rejected {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J : ℕ) (hb : 2 ≤ b) (v : ℝ) (e : ℤ)
    (hpc : s.pc = 188) (hs : s.status = .running) (hp : s.precision = some b)
    (he : realValue (s.reals 11) = (e : ℝ))
    (hL : realValue (s.reals 12) = samplerReducedLog b J v)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2)
    (hbad : ¬ 0 < -samplerRangeLog b J v e) :
    runFrom cachedEntryProgram A tape s 6 =
      cachedRadiusRejected (cachedRangePrefix s b) := by
  have hv := cached_range_prefix_values s b J hb v e he hL h2
  have hpref : ¬ 0 < realValue ((cachedRangePrefix s b).reals 16) := by
    rw [hv.2]
    exact hbad
  rw [show 6=4+2 by omega, runFrom_add, cached_range_prefix_steps A tape s b hpc hs hp]
  exact cached_radius_rejected_steps A tape (cachedRangePrefix s b) rfl hs hv.1 hpref

theorem cached_value_rejected {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J j m : ℕ) (hb : 2 ≤ b)
    (hjpos : 0 < j) (hj : j < 2^m) (hmb : m ≤ b)
    (hpc : s.pc = 100) (hs : s.status = .running) (hp : s.precision = some b)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m)
    (hz : s.naturals 17 = 0) (hJ : s.naturals 21 = J)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60)
    (hbad : ¬ 0 < -samplerRangeLog b J (samplerWordReduced j (Nat.log2 j))
      (samplerWordExponent (Nat.log2 j) m)) :
    let t := runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+45)
    t.pc = 410 ∧ t.status = .running ∧ t.precision = some b ∧
      t.memory = s.memory ∧ t.usedBits = s.usedBits ∧
      t.naturals 23 = 1 ∧ t.reals 13 = s.reals 13 ∧ t.reals 22 = s.reals 22 := by
  let v := samplerWordReduced j (Nat.log2 j)
  let e := samplerWordExponent (Nat.log2 j) m
  have hl := cached_logarithm_evaluate A tape s b J j m hb hjpos hj hmb
    hpc hs hp hjreg hmreg hz hJ hscaled
  dsimp only at hl
  obtain ⟨tpc, ts, tp, tm, tb, tE, tL, t9, t13, t22, tN⟩ := hl
  let t := runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+39)
  have t2 : realValue (t.reals 13) = samplerReducedLog b J 2 :=
    (congrArg realValue t13).trans h2
  have hc := cached_range_radius_rejected A tape t b J hb v e tpc ts tp tE tL t2 hbad
  change (runFrom cachedEntryProgram A tape s (4*Nat.log2 j+11*J+45)).pc = 410 ∧ _
  rw [show 4*Nat.log2 j+11*J+45 = (4*Nat.log2 j+11*J+39)+6 by omega,
    runFrom_add, hc]
  exact ⟨rfl, ts, tp, tm, tb, (by simp [cachedRadiusRejected]), t13, t22⟩

end SchurFormal.SamplerEntryVM
