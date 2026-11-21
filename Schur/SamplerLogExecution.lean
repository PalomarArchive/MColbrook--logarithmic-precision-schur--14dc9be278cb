module

public import Schur.SamplerLogProgram

public section
namespace SchurFormal.SamplerLogVM
open SchurFormal.Operational SchurFormal.SamplerOddVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem log_odd_loop {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (w ratio : ℝ)
    (hpc : s.pc = 6) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hmode : s.naturals 9 = 0)
    (hP : realValue (s.reals 0) = w) (hR : realValue (s.reals 1) = ratio)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    let final := runFrom logProgram A tape s (11 * J + 6)
    final.pc = 23 ∧ final.status = .running ∧ final.precision = some b ∧
      realValue (final.reals 2) =
        (samplerOddStates b w ratio (fun _ => false) J).2 ∧
      fitsPrecision b (final.reals 2) := by
  let u := projectState logEmbedding.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huMode : u.naturals 9 = 0 := hmode
  have huW : realValue (u.reals 0) = w := hP
  have huR : realValue (u.reals 1) = ratio := hR
  have hstart : StateRelation logEmbedding.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  obtain ⟨hret, hstatus, hactive⟩ := odd_entry_active A tape u b hb J 0
    huPc huS huP huJ huMode
  have he := runFrom_subroutine logEmbedding A tape u s hstart (11 * J + 6)
    (fun i hi _ => hactive i hi)
  have hv := odd_evaluate_entry A tape u b hb J 0 w ratio
    huPc huS huP huJ huMode huW huR hscaled
  have hm : oddNegative 0 = (fun _ => false) := by funext j; exact oddNegative_zero j
  rw [hm] at hv
  have hsrc := odd_return_from_entry A tape u b hb J 0 huPc huS huP huJ huMode
  have hprec : (runFrom oddProgram A tape u (11 * J + 6)).precision = some b := by
    rw [hsrc]
    have hf := (odd_after_frame (oddInitialize u b) b 0 0 J).2.2.1
    simpa only [oddReturn, oddInitialize, huP] using hf
  have hfit : fitsPrecision b ((runFrom oddProgram A tape u (11 * J + 6)).reals 2) := by
    rw [hsrc]
    cases J with
    | zero =>
      change fitsPrecision b (roundBits b 0)
      exact (roundBits_correct b hb 0).1
    | succ J =>
      change fitsPrecision b (roundBits b _)
      exact (roundBits_correct b hb _).1
  refine ⟨?_, he.2.2.2.2.2.2.trans hstatus,
    he.2.2.2.2.1.trans hprec, ?_, ?_⟩
  · have hpcret := he.1
    rw [hret] at hpcret
    exact hpcret
  · exact (congrArg realValue (he.2.1 2)).trans hv
  · exact (congrArg (fitsPrecision b) (he.2.1 2)).mpr hfit


theorem log_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hv : realValue (s.reals 5) = v)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    let final := runFrom logProgram A tape s (11 * J + 15)
    final.pc = 26 ∧ final.status = .running ∧
      realValue (final.reals 2) = samplerReducedLog b J v := by
  have hone : realValue (roundBits b 1) = 1 := by
    simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0
  have htwo : realValue (roundBits b 2) = 2 := by
    simpa only [zpow_one] using roundBits_exact_powerTwo b hb 1
  have hden : realValue (roundBits b (realValue (s.reals 5) +
      realValue (roundBits b 1))) ≠ 0 := by
    rw [hv, hone]
    exact (qrRoundReal_pos b hb (v + 1) (by linarith)).ne'
  have hpre := log_prefix_steps A tape s b hpc hs hp hden
  let pre := logPrefix s b
  let w := samplerLogArgument b v
  have hpreP : realValue (pre.reals 0) = w := by
    simp [pre, logPrefix, samplerLogArgument, qrRoundReal, hv, hone, w]
  have hpreR : realValue (pre.reals 1) = qrRoundReal b (w ^ 2) := by
    simp [pre, logPrefix, samplerLogArgument, qrRoundReal, hv, hone, w, pow_two]
  have hl := log_odd_loop A tape pre b hb J w (qrRoundReal b (w ^ 2))
    rfl (by exact hs) (by exact hp)
    (by simpa [pre, logPrefix] using hJ) (by simp [pre, logPrefix])
    hpreP hpreR hscaled
  dsimp only at hl
  obtain ⟨hlpc, hls, hlp, hlv, hlf⟩ := hl
  let mid := runFrom logProgram A tape pre (11 * J + 6)
  have hdoub : realValue (roundBits b (2 * realValue (mid.reals 2))) =
      2 * realValue (mid.reals 2) := by
    simpa only [zpow_one, mul_comm] using
      roundBits_exact_scaled b hb (mid.reals 2) hlf 1
  change (runFrom logProgram A tape s (11 * J + 15)).pc = 26 ∧ _
  rw [show 11 * J + 15 = 6 + ((11 * J + 6) + 3) by omega, runFrom_add,
    hpre, runFrom_add, log_finish_steps A tape mid b]
  · refine ⟨rfl, hls, ?_⟩
    change realValue (roundBits b (realValue (roundBits b 2) *
      realValue (mid.reals 2))) = _
    rw [htwo, hdoub]
    change 2 * realValue ((runFrom logProgram A tape pre (11 * J + 6)).reals 2) = _
    rw [hlv]
    rfl
  · exact hlpc
  · exact hls
  · exact hlp



theorem log_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hv : realValue (s.reals 5) = v)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    ∀ i < 11 * J + 15, (runFrom logProgram A tape s i).pc ≠ 26 := by
  have he := log_evaluate_entry A tape s b hb J v hpc hs hp hJ hv hv1 hv2 hscaled
  have hc : logProgram.code 26 = .halt 0 := by
    have h := log_code_outside 26 (Or.inr (by decide))
    exact h
  exact runFrom_prefix_avoids_halt A tape s (11 * J + 15) he.2.1 26 0 hc

theorem log_entry_error {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState logProgram) (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hv : realValue (s.reals 5) = v)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    |realValue ((runFrom logProgram A tape s (11 * J + 15)).reals 2) - Real.log v| ≤
      64 * (J : ℝ) ^ 2 * roundingUnit b + (1 / 9 : ℝ) ^ J := by
  obtain ⟨_, _, he⟩ := log_evaluate_entry A tape s b hb J v
    hpc hs hp hJ hv hv1 hv2 hscaled
  rw [he]
  obtain ⟨hu, hJu, _⟩ := samplerPrecision_basic (roundingUnit b) J
    (roundingUnit_pos b).le hscaled
  exact samplerReducedLog_error b hb J v hv1 hv2 hu hJu


end SchurFormal.SamplerLogVM
