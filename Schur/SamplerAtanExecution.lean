module

public import Schur.SamplerAtanProgram

public section
namespace SchurFormal.SamplerAtanVM
open SchurFormal.Operational SchurFormal.SamplerOddVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem atan_odd_loop {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (w ratio : ℝ)
    (hpc : s.pc = 6) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hmode : s.naturals 9 = 1)
    (hP : realValue (s.reals 0) = w) (hR : realValue (s.reals 1) = ratio)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    let final := runFrom atanProgram A tape s (11 * J + 6)
    final.pc = 23 ∧ final.status = .running ∧ final.precision = some b ∧
      realValue (final.reals 2) =
        (samplerOddStates b w ratio (fun j => decide (Odd j)) J).2 ∧
      fitsPrecision b (final.reals 2) := by
  let u := projectState atanEmbedding.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J := hJ
  have huMode : u.naturals 9 = 1 := hmode
  have huW : realValue (u.reals 0) = w := hP
  have huR : realValue (u.reals 1) = ratio := hR
  have hstart : StateRelation atanEmbedding.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  obtain ⟨hret, hstatus, hactive⟩ := odd_entry_active A tape u b hb J 1
    huPc huS huP huJ huMode
  have he := runFrom_subroutine atanEmbedding A tape u s hstart (11 * J + 6)
    (fun i hi _ => hactive i hi)
  have hv := odd_evaluate_entry A tape u b hb J 1 w ratio
    huPc huS huP huJ huMode huW huR hscaled
  have hm : oddNegative 1 = (fun j => decide (Odd j)) := by funext j; exact oddNegative_one j
  rw [hm] at hv
  have hsrc := odd_return_from_entry A tape u b hb J 1 huPc huS huP huJ huMode
  have hprec : (runFrom oddProgram A tape u (11 * J + 6)).precision = some b := by
    rw [hsrc]
    have hf := (odd_after_frame (oddInitialize u b) b 1 0 J).2.2.1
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


theorem atan_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (b : ℕ) (hb : 2 ≤ b) (J d : ℕ)
    (hJ32 : 32 ≤ J) (hd : d = 5 ∨ d = 239)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hdin : s.naturals 7 = d)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    let final := runFrom atanProgram A tape s (11 * J + 14)
    final.pc = 26 ∧ final.status = .running ∧
      realValue (final.reals 2) = samplerAtanReciprocal b J (d : ℝ) := by
  have hone : realValue (roundBits b 1) = 1 := by
    simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hdn : (d : ℝ) ≤ 239 := by
    rcases hd with rfl | rfl <;> norm_num
  have hJreal : (32 : ℝ) ≤ J := by exact_mod_cast hJ32
  have hdabs : |((d : ℤ) : ℝ)| ≤ 4 * ((J : ℝ) + 1) ^ 2 := by
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ d)]
    nlinarith
  have hcast := samplerSeriesInteger_exact b hb J (d : ℤ) hscaled hdabs
  push_cast at hcast
  have hden : realValue (roundBits b ((s.naturals 7 : ℕ) : ℝ)) ≠ 0 := by
    rw [hdin, hcast]
    exact_mod_cast hdpos.ne'
  have hpre := atan_prefix_steps A tape s b hpc hs hp hden
  let pre := atanPrefix s b
  let w := qrRoundReal b (1 / (d : ℝ))
  have hpreP : realValue (pre.reals 0) = w := by
    simp [pre, atanPrefix, qrRoundReal, hdin, hone, hcast, w]
  have hpreR : realValue (pre.reals 1) = qrRoundReal b (w ^ 2) := by
    simp [pre, atanPrefix, qrRoundReal, hdin, hone, hcast, w, pow_two]
  have hl := atan_odd_loop A tape pre b hb J w (qrRoundReal b (w ^ 2))
    rfl (by exact hs) (by exact hp)
    (by simpa [pre, atanPrefix] using hJ) (by simp [pre, atanPrefix])
    hpreP hpreR hscaled
  dsimp only at hl
  obtain ⟨hlpc, hls, hlp, hlv, hlf⟩ := hl
  let mid := runFrom atanProgram A tape pre (11 * J + 6)
  change (runFrom atanProgram A tape s (11 * J + 14)).pc = 26 ∧ _
  rw [show 11 * J + 14 = 6 + ((11 * J + 6) + 2) by omega, runFrom_add,
    hpre, runFrom_add, atan_finish_steps A tape mid hlpc hls]
  exact ⟨rfl, hls, hlv⟩

theorem atan_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState atanProgram) (b : ℕ) (hb : 2 ≤ b) (J d : ℕ)
    (hJ32 : 32 ≤ J) (hd : d = 5 ∨ d = 239)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hdin : s.naturals 7 = d)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    ∀ i < 11 * J + 14, (runFrom atanProgram A tape s i).pc ≠ 26 := by
  have he := atan_evaluate_entry A tape s b hb J d hJ32 hd hpc hs hp hJ hdin hscaled
  have hc : atanProgram.code 26 = .halt 0 := atan_code_outside 26 (Or.inr (by decide))
  exact runFrom_prefix_avoids_halt A tape s (11 * J + 14) he.2.1 26 0 hc

end SchurFormal.SamplerAtanVM
