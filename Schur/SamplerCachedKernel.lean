module

public import Schur.SamplerCachedFront
public import Schur.SamplerCachedValue

/-! Every-path finite Gaussian entry refinement, including both guards. -/

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational SchurFormal.RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure CachedEntryReturn (s t : MachineState cachedEntryProgram)
    (b start m : ℕ) (expected : Option ℂ) : Prop where
  pc : t.pc = 410
  status : t.status = .running
  precision : t.precision = some b
  memory : t.memory = s.memory
  usedBits : t.usedBits = start+2*m
  value : cachedEntryResult t = expected
  logTwo : t.reals 13 = s.reals 13
  pi : t.reals 22 = s.reals 22

theorem cached_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m ell b J : ℕ)
    (hell1 : 1 ≤ ell) (hem : ell ≤ m) (hb : 2 ≤ b) (hmb : m ≤ b) (hJpos : 1 ≤ J)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 20 = m) (hell : s.naturals 22 = ell) (hJ : s.naturals 21 = J)
    (hused : s.usedBits = start) (hcap : start+2*m ≤ cap)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22) = samplerRoundedPi b J)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60) :
    ∃ steps ≤ 256*(m+J+1),
      CachedEntryReturn s (runFrom cachedEntryProgram A tape s steps) b start m
        (samplerWordEntry b J ell m (readWord tape start m) (readWord tape (start+m) m)) := by
  let j1 := readWord tape start m
  let j2 := readWord tape (start+m) m
  let d := m-ell+1
  let F := 13*m+3*d+59
  let x := runFrom cachedEntryProgram A tape s F
  have hf := cached_entry_front A tape s start m ell b hpc hs hp hm hell hused hcap hb hmb
  dsimp only at hf
  obtain ⟨xpc, xs, xp, xm, xb, x18, x19, x20, x21, xz, xf, xlo, xhi, xu, x13, x22⟩ := hf
  change x.pc = 90 at xpc
  change x.status = .running at xs
  change x.precision = some b at xp
  change x.memory = s.memory at xm
  change x.usedBits = start+2*m at xb
  change x.naturals 18 = j1 at x18
  change x.naturals 20 = m at x20
  change x.naturals 21 = s.naturals 21 at x21
  change x.naturals 17 = 0 at xz
  change x.naturals 23 = 0 at xf
  change x.naturals 26 = 2^d at xlo
  change x.naturals 27 = 2^m-2^d at xhi
  change realValue (x.reals 9) = samplerEndpoint m j2 at xu
  change x.reals 13 = s.reals 13 at x13
  change x.reals 22 = s.reals 22 at x22
  have hj1 : j1 < 2^m := readWord_lt tape start m
  have hj2 : j2 < 2^m := readWord_lt tape (start+m) m
  have hnormal := samplerWordEntry_integer_guards b J ell m j1 j2 hell1 hem hj1 hj2
  have hd : d ≤ m+1 := by dsimp [d]; omega
  have hF : F ≤ 16*m+62 := by dsimp [F]; omega
  by_cases hlo : j1 < 2^d
  · have hlx : x.naturals 18 < x.naturals 26 := by rw [x18, xlo]; exact hlo
    have he := cached_guard_low_rejected_steps A tape x xpc xs hlx
    have hw : samplerWordEntry b J ell m j1 j2 = none := by
      rw [hnormal]
      simp [hlo, d]
    have hv : cachedEntryResult (cachedRadiusRejected x) = none := by
      simp [cachedEntryResult, cachedRadiusRejected]
    have hret : CachedEntryReturn s (runFrom cachedEntryProgram A tape s (F+2))
        b start m (samplerWordEntry b J ell m j1 j2) := by
      rw [runFrom_add, he]
      exact ⟨rfl, xs, xp, xm, xb, hv.trans hw.symm, x13, x22⟩
    exact ⟨F+2, by omega, hret⟩
  · have hlo' : 2^d ≤ j1 := Nat.le_of_not_gt hlo
    by_cases hhi : 2^m-2^d < j1
    · have hlx : x.naturals 26 ≤ x.naturals 18 := by rw [xlo, x18]; exact hlo'
      have hhx : x.naturals 27 < x.naturals 18 := by rw [xhi, x18]; exact hhi
      have he := cached_guard_high_rejected_steps A tape x xpc xs hlx hhx
      have hw : samplerWordEntry b J ell m j1 j2 = none := by
        rw [hnormal]
        simp [hlo, hhi, d]
      have hv : cachedEntryResult (cachedRadiusRejected x) = none := by
        simp [cachedEntryResult, cachedRadiusRejected]
      have hret : CachedEntryReturn s (runFrom cachedEntryProgram A tape s (F+3))
          b start m (samplerWordEntry b J ell m j1 j2) := by
        rw [runFrom_add, he]
        exact ⟨rfl, xs, xp, xm, xb, hv.trans hw.symm, x13, x22⟩
      exact ⟨F+3, by omega, hret⟩
    · have hhi' : j1 ≤ 2^m-2^d := Nat.le_of_not_gt hhi
      have hjpos : 0 < j1 := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ)^d) hlo'
      obtain ⟨hklo, hkhi⟩ := samplerWord_binade j1 hjpos
      have hk : Nat.log2 j1 < m := (samplerWordReduced_bounds j1 (Nat.log2 j1) m hj1 hklo hkhi).2.2
      have hlx : x.naturals 26 ≤ x.naturals 18 := by rw [xlo, x18]; exact hlo'
      have hhx : x.naturals 18 ≤ x.naturals 27 := by rw [x18, xhi]; exact hhi'
      have hg := cached_guard_accepted_steps A tape x xpc xs xz hlx hhx
      let q := cachedGuardReady x
      have qj : q.naturals 11 = j1 := by simpa [q, cachedGuardReady] using x18
      have qm : q.naturals 12 = m := by simpa [q, cachedGuardReady] using x20
      have qJ : q.naturals 21 = J := x21.trans hJ
      have q2 : realValue (q.reals 13) = samplerReducedLog b J 2 :=
        (congrArg realValue x13).trans h2
      have qpi : realValue (q.reals 22) = samplerRoundedPi b J :=
        (congrArg realValue x22).trans hpi
      by_cases hpos : 0 < -samplerRangeLog b J (samplerWordReduced j1 (Nat.log2 j1))
          (samplerWordExponent (Nat.log2 j1) m)
      · have he := cached_value_success A tape q b J j1 m hb hJpos hjpos hj1 hmb
          (samplerEndpoint m j2) rfl xs xp qj qm xz qJ q2 qpi xu hscaled hpos
        dsimp only at he
        obtain ⟨epc, es, ep, em, eb, ef, e13, e22, ev⟩ := he
        let E := runFrom cachedEntryProgram A tape q (4*Nat.log2 j1+35*J+66)
        have flag : E.naturals 23 = 0 := ef.trans xf
        have value : cachedEntryResult E =
            some (samplerFiniteEntry b J (samplerWordReduced j1 (Nat.log2 j1))
              (samplerWordExponent (Nat.log2 j1) m) (samplerEndpoint m j2)) := by
          simp only [cachedEntryResult, ite_eq_left flag]
          exact congrArg (some : ℂ → Option ℂ) ev
        have hw : samplerWordEntry b J ell m j1 j2 =
            some (samplerFiniteEntry b J (samplerWordReduced j1 (Nat.log2 j1))
              (samplerWordExponent (Nat.log2 j1) m) (samplerEndpoint m j2)) := by
          rw [hnormal]
          simp [hlo, hhi, hpos, d]
        have hret : CachedEntryReturn s
            (runFrom cachedEntryProgram A tape s (F+4+(4*Nat.log2 j1+35*J+66)))
            b start m (samplerWordEntry b J ell m j1 j2) := by
          rw [show F+4+(4*Nat.log2 j1+35*J+66) =
              F+(4+(4*Nat.log2 j1+35*J+66)) by omega,
            runFrom_add, runFrom_add, hg]
          exact ⟨epc, es, ep, em.trans xm, eb.trans xb, value.trans hw.symm,
            e13.trans x13, e22.trans x22⟩
        exact ⟨F+4+(4*Nat.log2 j1+35*J+66), by omega, hret⟩
      · have he := cached_value_rejected A tape q b J j1 m hb hjpos hj1 hmb
          rfl xs xp qj qm xz qJ q2 hscaled hpos
        dsimp only at he
        obtain ⟨epc, es, ep, em, eb, ef, e13, e22⟩ := he
        let E := runFrom cachedEntryProgram A tape q (4*Nat.log2 j1+11*J+45)
        have flag : E.naturals 23 = 1 := ef
        have value : cachedEntryResult E = none := by
          simp [cachedEntryResult, flag]
        have hw : samplerWordEntry b J ell m j1 j2 = none := by
          rw [hnormal]
          simp [hlo, hhi, hpos, d]
        have hret : CachedEntryReturn s
            (runFrom cachedEntryProgram A tape s (F+4+(4*Nat.log2 j1+11*J+45)))
            b start m (samplerWordEntry b J ell m j1 j2) := by
          rw [show F+4+(4*Nat.log2 j1+11*J+45) =
              F+(4+(4*Nat.log2 j1+11*J+45)) by omega,
            runFrom_add, runFrom_add, hg]
          exact ⟨epc, es, ep, em.trans xm, eb.trans xb, value.trans hw.symm,
            e13.trans x13, e22.trans x22⟩
        exact ⟨F+4+(4*Nat.log2 j1+11*J+45), by omega, hret⟩


theorem cached_entry_return_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m ell b J : ℕ)
    (hell1 : 1 ≤ ell) (hem : ell ≤ m) (hb : 2 ≤ b) (hmb : m ≤ b) (hJpos : 1 ≤ J)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 20 = m) (hell : s.naturals 22 = ell) (hJ : s.naturals 21 = J)
    (hused : s.usedBits = start) (hcap : start+2*m ≤ cap)
    (h2 : realValue (s.reals 13) = samplerReducedLog b J 2)
    (hpi : realValue (s.reals 22) = samplerRoundedPi b J)
    (hscaled : roundingUnit b * ((J : ℝ)+1)^2 ≤ 1/(2 : ℝ)^60) :
    ∃ steps ≤ 256*(m+J+1),
      CachedEntryReturn s (runFrom cachedEntryProgram A tape s steps) b start m
        (samplerWordEntry b J ell m (readWord tape start m) (readWord tape (start+m) m)) ∧
      ∀ i < steps, (runFrom cachedEntryProgram A tape s i).pc ≠ 410 := by
  obtain ⟨steps, hsteps, hret⟩ := cached_entry_return A tape s start m ell b J
    hell1 hem hb hmb hJpos hpc hs hp hm hell hJ hused hcap h2 hpi hscaled
  have hc : cachedEntryProgram.code 410 = .halt 0 :=
    entry_control_code cachedEntryFallback 410 (by decide)
  have ha := runFrom_prefix_avoids_halt A tape s steps hret.status 410 0 hc
  exact ⟨steps, hsteps, hret, ha⟩

end SchurFormal.SamplerEntryVM
