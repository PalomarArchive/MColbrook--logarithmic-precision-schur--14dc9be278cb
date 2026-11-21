module

public import Schur.SamplerTrigProgram

public section
namespace SchurFormal.SamplerTrigVM
open SchurFormal.Operational SchurFormal.SamplerTaylorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem trig_taylor_loop {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b : ℕ) (hb : 2 ≤ b) (J offset : ℕ)
    (hJpos : 1 ≤ J) (ho : offset ≤ 1) (x : ℝ)
    (hpc : s.pc = 8) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J - 1) (hoffset : s.naturals 7 = offset)
    (hP : realValue (s.reals 0) = x ^ offset / ((offset.factorial : ℕ) : ℝ))
    (hR : realValue (s.reals 1) = qrRoundReal b (x ^ 2))
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    let final := runFrom trigProgram A tape s (12 * (J - 1) + 6)
    final.pc = 25 ∧ final.status = .running ∧ final.precision = some b ∧
      realValue (final.reals 2) = samplerRoundedTrig b J x offset := by
  let u := projectState trigEmbedding.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huP : u.precision = some b := hp
  have huJ : u.naturals 4 = J - 1 := hJ
  have huOffset : u.naturals 7 = offset := hoffset
  have huW : realValue (u.reals 0) = x ^ offset / ((offset.factorial : ℕ) : ℝ) := hP
  have huR : realValue (u.reals 1) = qrRoundReal b (x ^ 2) := hR
  have hstart : StateRelation trigEmbedding.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  obtain ⟨hret, hstatus, hactive⟩ := taylor_entry_active A tape u b hb (J - 1) offset
    huPc huS huP huJ huOffset
  have he := runFrom_subroutine trigEmbedding A tape u s hstart (12 * (J - 1) + 6)
    (fun i hi _ => hactive i hi)
  have hv := taylor_evaluate_entry A tape u b hb J offset hJpos ho x
    huPc huS huP huJ huOffset huW huR hscaled
  have hsrc := taylor_return_from_entry A tape u b hb (J - 1) offset
    huPc huS huP huJ huOffset
  have hprec : (runFrom taylorProgram A tape u (12 * (J - 1) + 6)).precision = some b := by
    rw [hsrc]
    have hf := (taylor_after_frame (taylorInitialize u b) b offset 0 (J - 1)).2.2.1
    simpa only [taylorReturn, taylorInitialize, huP] using hf
  refine ⟨?_, he.2.2.2.2.2.2.trans hstatus,
    he.2.2.2.2.1.trans hprec, ?_⟩
  · have hpcret := he.1
    rw [hret] at hpcret
    exact hpcret
  · exact (congrArg realValue (he.2.1 2)).trans hv

theorem trig_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b : ℕ) (hb : 2 ≤ b) (J offset : ℕ)
    (hJpos : 1 ≤ J) (ho : offset ≤ 1) (x : ℝ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hoffset : s.naturals 7 = offset)
    (hx : realValue (s.reals 6) = x)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    let final := runFrom trigProgram A tape s (12 * (J - 1) + 15)
    final.pc = 28 ∧ final.status = .running ∧
      realValue (final.reals 2) = samplerRoundedTrig b J x offset := by
  have hone : realValue (roundBits b 1) = 1 := by
    simpa only [zpow_zero] using roundBits_exact_powerTwo b hb 0
  have hpre := trig_prefix_steps A tape s b hpc hs hp
  let pre := trigPrefix s b
  have hpreP : realValue (pre.reals 0) = x ^ offset / ((offset.factorial : ℕ) : ℝ) := by
    have he : offset = 0 ∨ offset = 1 := by omega
    rcases he with rfl | rfl <;>
      simp [pre, trigPrefix, hoffset, hone, hx]
  have hpreR : realValue (pre.reals 1) = qrRoundReal b (x ^ 2) := by
    simp [pre, trigPrefix, qrRoundReal, hx, pow_two]
  have hl := trig_taylor_loop A tape pre b hb J offset hJpos ho x
    rfl (by exact hs) (by exact hp)
    (by simp [pre, trigPrefix, hJ]) (by simpa [pre, trigPrefix] using hoffset)
    hpreP hpreR hscaled
  dsimp only at hl
  obtain ⟨hlpc, hls, hlp, hlv⟩ := hl
  let mid := runFrom trigProgram A tape pre (12 * (J - 1) + 6)
  change (runFrom trigProgram A tape s (12 * (J - 1) + 15)).pc = 28 ∧ _
  rw [show 12 * (J - 1) + 15 = 7 + ((12 * (J - 1) + 6) + 2) by omega,
    runFrom_add, hpre, runFrom_add, trig_finish_steps A tape mid hlpc hls]
  exact ⟨rfl, hls, hlv⟩

theorem trig_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState trigProgram) (b : ℕ) (hb : 2 ≤ b) (J offset : ℕ)
    (hJpos : 1 ≤ J) (ho : offset ≤ 1) (x : ℝ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hoffset : s.naturals 7 = offset)
    (hx : realValue (s.reals 6) = x)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    ∀ i < 12 * (J - 1) + 15, (runFrom trigProgram A tape s i).pc ≠ 28 := by
  have he := trig_evaluate_entry A tape s b hb J offset hJpos ho x
    hpc hs hp hJ hoffset hx hscaled
  have hc : trigProgram.code 28 = .halt 0 := trig_code_outside 28 (Or.inr (by decide))
  exact runFrom_prefix_avoids_halt A tape s (12 * (J - 1) + 15) he.2.1 28 0 hc

end SchurFormal.SamplerTrigVM
