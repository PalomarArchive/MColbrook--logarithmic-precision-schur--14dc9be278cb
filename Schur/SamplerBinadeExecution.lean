module

public import Schur.SamplerBinadeProgram

public section
namespace SchurFormal.SamplerBinadeVM
open SchurFormal.Operational SchurFormal.SelectorVM
set_option autoImplicit false

theorem selector_iterate_metadata (v base e p k : ℕ) (s : MachineState selectorProgram) :
    (iterateAfter v base e p s k).reals = s.reals ∧
      (iterateAfter v base e p s k).precision = s.precision ∧
      (iterateAfter v base e p s k).memory = s.memory ∧
      (iterateAfter v base e p s k).usedBits = s.usedBits := by
  induction k generalizing e p s with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    simpa only [iterateAfter, iterationState] using
      ih (e + 1) (p * base) (iterationState s v base e p)

theorem selector_binade_power {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (j : ℕ) (hj : 0 < j) (s : MachineState selectorProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hu : s.naturals 0 = j + 1) (hv : s.naturals 3 = 2)
    (hbase : s.naturals 4 = 2) :
    (runFrom selectorProgram A tape s (4 * Nat.log2 j + 5)).naturals 6 =
      2 ^ Nat.log2 j := by
  obtain ⟨hbefore, hterminal⟩ := binade_comparisons j hj
  rw [selector_return_steps A tape (j + 1) 2 2 (Nat.log2 j) s
    hpc hs hu hv hbase hbefore hterminal]
  have h := (iterateAfter_ready (j + 1) 2 2 0 1 (Nat.log2 j) (initializeState s)
    (initialize_ready s (j + 1) 2 2 hs hu hv hbase)).power
  simpa [selectorAfter, returnState] using h


theorem binade_selector_loop {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (j : ℕ) (hj : 0 < j)
    (hpc : s.pc = 4) (hs : s.status = .running)
    (hnum : s.naturals 14 = j + 1) (hden : s.naturals 3 = 2)
    (hbase : s.naturals 4 = 2) :
    let final := runFrom binadeProgram A tape s (4 * Nat.log2 j + 5)
    final.pc = 13 ∧ final.status = .running ∧
      final.precision = s.precision ∧ final.memory = s.memory ∧
      final.usedBits = s.usedBits ∧ final.naturals 5 = Nat.log2 j ∧
      final.naturals 6 = 2 ^ Nat.log2 j := by
  let u := projectState binadeEmbedding.toRegisterEmbedding 0 s
  have upc : u.pc = 0 := rfl
  have us : u.status = .running := hs
  have unum : u.naturals 0 = j + 1 := hnum
  have uden : u.naturals 3 = 2 := hden
  have ubase : u.naturals 4 = 2 := hbase
  have hstart : StateRelation binadeEmbedding.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  have ha := binade_selector_active A tape j hj u upc us unum uden ubase
  have he := runFrom_subroutine binadeEmbedding A tape u s hstart
    (4 * Nat.log2 j + 5) (fun i hi _ => ha i hi)
  have hresult := binade_selector_returns A tape j hj u upc us unum uden ubase
  have hpower := selector_binade_power A tape j hj u upc us unum uden ubase
  obtain ⟨hbefore, hterminal⟩ := binade_comparisons j hj
  have hsrc := selector_return_steps A tape (j + 1) 2 2 (Nat.log2 j) u
    upc us unum uden ubase hbefore hterminal
  have hf := selector_iterate_metadata 2 2 0 1 (Nat.log2 j) (initializeState u)
  have hprec : (runFrom selectorProgram A tape u (4 * Nat.log2 j + 5)).precision =
      s.precision := by
    rw [hsrc]
    simpa only [selectorAfter, returnState, initializeState, u, projectState] using hf.2.1
  have hmem : (runFrom selectorProgram A tape u (4 * Nat.log2 j + 5)).memory =
      s.memory := by
    rw [hsrc]
    simpa only [selectorAfter, returnState, initializeState, u, projectState] using hf.2.2.1
  have hbits : (runFrom selectorProgram A tape u (4 * Nat.log2 j + 5)).usedBits =
      s.usedBits := by
    rw [hsrc]
    simpa only [selectorAfter, returnState, initializeState, u, projectState] using hf.2.2.2
  refine ⟨?_, he.2.2.2.2.2.2.trans hresult.1,
    he.2.2.2.2.1.trans hprec, he.2.2.2.1.trans hmem,
    he.2.2.2.2.2.1.trans hbits, (he.2.2.1 5).trans hresult.2.2,
    (he.2.2.1 6).trans hpower⟩
  have hc := he.1
  rw [hresult.2.1] at hc
  exact hc



theorem binade_selector_parameter_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (j : ℕ) (hj : 0 < j)
    (hpc : s.pc = 4) (hs : s.status = .running)
    (hnum : s.naturals 14 = j + 1) (hden : s.naturals 3 = 2)
    (hbase : s.naturals 4 = 2)
    (reg : Fin 15) (hreg : 9 ≤ reg.val) (hreg14 : reg.val ≠ 14) :
    (runFrom binadeProgram A tape s (4 * Nat.log2 j + 5)).naturals reg =
      s.naturals reg := by
  let u := projectState binadeEmbedding.toRegisterEmbedding 0 s
  have upc : u.pc = 0 := rfl
  have us : u.status = .running := hs
  have unum : u.naturals 0 = j + 1 := hnum
  have uden : u.naturals 3 = 2 := hden
  have ubase : u.naturals 4 = 2 := hbase
  have hstart : StateRelation binadeEmbedding.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  have ha := binade_selector_active A tape j hj u upc us unum uden ubase
  apply subroutine_natural_frame binadeEmbedding A tape u s hstart _
    (fun i hi => ha i hi) reg
  intro i he
  have hv := congrArg Fin.val he
  change (if i.val = 0 then 14 else i.val) = reg.val at hv
  have hi : i.val < 9 := i.isLt
  split_ifs at hv <;> omega



theorem binade_finish_values (b : ℕ) (hb : 2 ≤ b)
    (s : MachineState binadeProgram) (j m k : ℕ)
    (hj : j < 2 ^ m) (hmb : m ≤ b) (hkm : k ≤ m)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m)
    (hkreg : s.naturals 5 = k) (hpreg : s.naturals 6 = 2 ^ k) :
    realValue ((binadeFinish s b).reals 0) = samplerWordReduced j k ∧
      realValue ((binadeFinish s b).reals 2) = ((samplerWordExponent k m : ℤ) : ℝ) := by
  have hfitj : (j : ℤ).natAbs < 2 ^ b := by
    simpa only [Int.natAbs_natCast] using hj.trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hmb)
  have hcastj : realValue (roundBits b (j : ℝ)) = (j : ℝ) := by
    simpa only [Int.cast_natCast] using roundBits_exact_integer b hb (j : ℤ) hfitj
  have hcastp : realValue (roundBits b ((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k := by
    simpa only [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
      roundBits_exact_powerTwo b hb (k : ℤ)
  have hfitd : ((m - k : ℕ) : ℤ).natAbs < 2 ^ b := by
    simp only [Int.natAbs_natCast]
    exact (Nat.sub_le m k).trans_lt (hmb.trans_lt (samplerNatural_lt_powerTwo b))
  have hcastd : realValue (roundBits b ((m - k : ℕ) : ℝ)) = ((m - k : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using roundBits_exact_integer b hb ((m - k : ℕ) : ℤ) hfitd
  have hid : ((samplerWordExponent k m : ℤ) : ℝ) = -((m - k : ℕ) : ℝ) := by
    simp only [samplerWordExponent, Int.cast_sub, Int.cast_natCast]
    rw [Nat.cast_sub hkm]
    ring
  have hexact := samplerWordExponent_exact b hb m k hmb hkm
  have hzero : realValue (roundBits b 0) = 0 := qrRoundReal_zero b
  have hraw0 : (binadeFinish s b).reals 0 =
      roundBits b (realValue (roundBits b ((s.naturals 11 : ℕ) : ℝ)) /
        realValue (roundBits b ((s.naturals 6 : ℕ) : ℝ))) := by rfl
  have hraw2 : (binadeFinish s b).reals 2 =
      roundBits b (realValue (roundBits b 0) -
        realValue (roundBits b ((s.naturals 12 - s.naturals 5 : ℕ) : ℝ))) := by rfl
  constructor
  · rw [hraw0, hjreg, hpreg, hcastj, hcastp]
    exact samplerWordReduced_exact b hb m j k hmb hj
  · rw [hraw2, hmreg, hkreg, hzero, hcastd, zero_sub, hid]
    rw [hid] at hexact
    exact hexact


theorem binade_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (b : ℕ) (hb : 2 ≤ b) (j m : ℕ)
    (hjpos : 0 < j) (hj : j < 2 ^ m) (hmb : m ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m) :
    let final := runFrom binadeProgram A tape s (4 * Nat.log2 j + 17)
    final.pc = 21 ∧ final.status = .running ∧
      final.precision = some b ∧ final.usedBits = s.usedBits ∧
      final.memory = s.memory ∧ final.naturals 5 = Nat.log2 j ∧
      realValue (final.reals 0) = samplerWordReduced j (Nat.log2 j) ∧
      realValue (final.reals 2) =
        ((samplerWordExponent (Nat.log2 j) m : ℤ) : ℝ) := by
  let pre := binadeInitialize s
  have hnum : pre.naturals 14 = j + 1 := by simp [pre, binadeInitialize, hjreg]
  have hden : pre.naturals 3 = 2 := by simp [pre, binadeInitialize]
  have hbase : pre.naturals 4 = 2 := by simp [pre, binadeInitialize]
  have hloop := binade_selector_loop A tape pre j hjpos rfl hs hnum hden hbase
  dsimp only at hloop
  obtain ⟨hmidpc, hmids, hmidp, hmidmem, hmidbits, hmidk, hmidpower⟩ := hloop
  let mid := runFrom binadeProgram A tape pre (4 * Nat.log2 j + 5)
  have hjmid : mid.naturals 11 = j := by
    have h := binade_selector_parameter_frame A tape pre j hjpos rfl hs hnum hden hbase
      (⟨11, by decide⟩ : Fin 15) (by decide) (by decide)
    have hh : pre.naturals 11 = s.naturals 11 := rfl
    exact h.trans (hh.trans hjreg)
  have hmmid : mid.naturals 12 = m := by
    have h := binade_selector_parameter_frame A tape pre j hjpos rfl hs hnum hden hbase
      (⟨12, by decide⟩ : Fin 15) (by decide) (by decide)
    have hh : pre.naturals 12 = s.naturals 12 := rfl
    exact h.trans (hh.trans hmreg)
  obtain ⟨hlo, hhi⟩ := samplerWord_binade j hjpos
  have hkm := (samplerWordReduced_bounds j (Nat.log2 j) m hj hlo hhi).2.2.le
  have hpcast : realValue (roundBits b ((2 ^ Nat.log2 j : ℕ) : ℝ)) =
      (2 : ℝ) ^ Nat.log2 j := by
    simpa only [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
      roundBits_exact_powerTwo b hb (Nat.log2 j : ℤ)
  have hdiv : realValue (roundBits b ((mid.naturals 6 : ℕ) : ℝ)) ≠ 0 := by
    rw [hmidpower, hpcast]
    positivity
  have hp' : mid.precision = some b := hmidp.trans hp
  have hfinish := binade_finish_steps A tape mid b hmidpc hmids hp' hdiv
  have hvalues := binade_finish_values b hb mid j m (Nat.log2 j) hj hmb hkm
    hjmid hmmid hmidk hmidpower
  have hinit := binade_initialize_steps A tape s hpc hs
  change (runFrom binadeProgram A tape s (4 * Nat.log2 j + 17)).pc = 21 ∧ _
  rw [show 4 * Nat.log2 j + 17 = 4 + ((4 * Nat.log2 j + 5) + 8) by omega,
    runFrom_add, hinit, runFrom_add, hfinish]
  refine ⟨rfl, hmids, hp', hmidbits, hmidmem, ?_, hvalues.1, hvalues.2⟩
  change mid.naturals 5 = Nat.log2 j
  exact hmidk

theorem binade_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (b : ℕ) (hb : 2 ≤ b) (j m : ℕ)
    (hjpos : 0 < j) (hj : j < 2 ^ m) (hmb : m ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hjreg : s.naturals 11 = j) (hmreg : s.naturals 12 = m) :
    ∀ i < 4 * Nat.log2 j + 17, (runFrom binadeProgram A tape s i).pc ≠ 21 := by
  have he := binade_evaluate_entry A tape s b hb j m hjpos hj hmb hpc hs hp hjreg hmreg
  have hc : binadeProgram.code 21 = .halt 0 := binade_code_outside 21 (Or.inr (by decide))
  exact runFrom_prefix_avoids_halt A tape s (4 * Nat.log2 j + 17) he.2.1 21 0 hc


end SchurFormal.SamplerBinadeVM
