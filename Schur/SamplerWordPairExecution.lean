module

public import Schur.SamplerWordPairProgram

public section
namespace SchurFormal.SamplerWordPairVM
open SchurFormal.Operational SchurFormal.RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem pair_sample_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState pairProgram) (start m b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hm : s.naturals 3 = m) (hused : s.usedBits = start)
    (hcap : start + 2 * m ≤ cap) (hb : 2 ≤ b)
    (hmb : m ≤ b) (hp : s.precision = some b) :
    let final := runFrom pairProgram A tape s (10 * m + 29)
    final.pc = 39 ∧ final.status = .running ∧ final.usedBits = start + 2 * m ∧
      final.precision = some b ∧ final.memory = s.memory ∧
      final.naturals 11 = readWord tape start m ∧
      final.naturals 12 = readWord tape (start + m) m ∧
      realValue (final.reals 2) = (readWord tape start m : ℝ) / (2 : ℝ) ^ m ∧
      realValue (final.reals 3) = (readWord tape (start + m) m : ℝ) / (2 : ℝ) ^ m := by
  let k := 5 * m + 10
  let p := pairInitialize s
  have phm : p.naturals 3 = m := by simpa [p, pairInitialize] using hm
  have hcap1 : start + m ≤ cap := by omega
  have hcap2 : (start + m) + m ≤ cap := by omega
  have hfirst := word_linked_return pairFirstEmbedding (fun _ h => h)
    A tape p start m b rfl hs phm hused hcap1 hb hmb hp
  dsimp only at hfirst
  let f := runFrom pairProgram A tape p k
  change f.pc = 17 ∧ f.status = .running ∧ f.precision = some b ∧
    f.usedBits = start + m ∧ f.memory = p.memory ∧ f.naturals 3 = m ∧
    f.naturals 5 = readWord tape start m ∧
    realValue (f.reals 0) = (readWord tape start m : ℝ) / (2 : ℝ) ^ m at hfirst
  obtain ⟨fpc, fs, fp, fb, fmem, fm, fw, fv⟩ := hfirst
  have hfFrame := word_linked_outside_frame pairFirstEmbedding (fun _ h => h)
    A tape p start m b rfl hs phm hused hcap1 hb hp
  have hz1 : f.naturals 10 = 0 := by
    have hf := hfFrame.2 (⟨10, by decide⟩ : Fin 13) (by
      intro i he
      have hv := congrArg Fin.val he
      change 0 + i.val = 10 at hv
      have hi : i.val < 10 := i.isLt
      omega)
    simpa [f, k, p, pairInitialize] using hf
  let q := pairMiddle f
  have qm : q.naturals 3 = m := by simpa [q, pairMiddle] using fm
  have qs : q.status = .running := fs
  have qp : q.precision = some b := fp
  have qb : q.usedBits = start + m := fb
  have hsecond := word_linked_return pairSecondEmbedding (fun _ h => h)
    A tape q (start + m) m b rfl qs qm qb hcap2 hb hmb qp
  dsimp only at hsecond
  let g := runFrom pairProgram A tape q k
  change g.pc = 36 ∧ g.status = .running ∧ g.precision = some b ∧
    g.usedBits = (start + m) + m ∧ g.memory = q.memory ∧ g.naturals 3 = m ∧
    g.naturals 5 = readWord tape (start + m) m ∧
    realValue (g.reals 0) = (readWord tape (start + m) m : ℝ) / (2 : ℝ) ^ m at hsecond
  obtain ⟨gpc, gs, gp, gb, gmem, gm, gw, gv⟩ := hsecond
  have hgFrame := word_linked_outside_frame pairSecondEmbedding (fun _ h => h)
    A tape q (start + m) m b rfl qs qm qb hcap2 hb qp
  have hz2 : g.naturals 10 = 0 := by
    have hf := hgFrame.2 (⟨10, by decide⟩ : Fin 13) (by
      intro i he
      have hv := congrArg Fin.val he
      change 0 + i.val = 10 at hv
      have hi : i.val < 10 := i.isLt
      omega)
    simpa [g, k, q, pairMiddle, hz1] using hf
  have hr1 : realValue (g.reals 2) = (readWord tape start m : ℝ) / (2 : ℝ) ^ m := by
    have hf := hgFrame.1 (⟨2, by decide⟩ : Fin 4) (by
      intro i he
      have hv := congrArg Fin.val he
      change 0 + i.val = 2 at hv
      have hi : i.val < 2 := i.isLt
      omega)
    change g.reals 2 = q.reals 2 at hf
    rw [hf]
    exact fv
  have hw1 : g.naturals 11 = readWord tape start m := by
    have hf := hgFrame.2 (⟨11, by decide⟩ : Fin 13) (by
      intro i he
      have hv := congrArg Fin.val he
      change 0 + i.val = 11 at hv
      have hi : i.val < 10 := i.isLt
      omega)
    change g.naturals 11 = q.naturals 11 at hf
    rw [hf]
    exact fw
  have hinit := pair_initialize_steps A tape s hpc hs
  have hmiddle := pair_middle_steps A tape f fpc fs hz1
  have hfinish := pair_finish_steps A tape g gpc gs hz2
  change (runFrom pairProgram A tape s (10 * m + 29)).pc = 39 ∧ _
  rw [show 10 * m + 29 = 2 + (k + (4 + (k + 3))) by dsimp [k]; omega,
    runFrom_add, hinit, runFrom_add, runFrom_add, hmiddle, runFrom_add, hfinish]
  refine ⟨rfl, gs, ?_, gp, ?_, ?_, ?_, ?_, ?_⟩
  · change g.usedBits = start + 2 * m
    rw [gb]
    omega
  · exact gmem.trans fmem
  · simpa [pairFinish] using hw1
  · simpa [pairFinish] using gw
  · simpa [pairFinish] using hr1
  · simpa [pairFinish] using gv

theorem pair_sample_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState pairProgram) (start m b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hm : s.naturals 3 = m) (hused : s.usedBits = start)
    (hcap : start + 2 * m ≤ cap) (hb : 2 ≤ b)
    (hmb : m ≤ b) (hp : s.precision = some b) :
    ∀ i < 10 * m + 29, (runFrom pairProgram A tape s i).pc ≠ 39 := by
  have he := pair_sample_return A tape s start m b hpc hs hm hused hcap hb hmb hp
  have hc : pairProgram.code 39 = .halt 0 := pair_code_outside 39 (Or.inr (Or.inr (by decide)))
  exact runFrom_prefix_avoids_halt A tape s (10 * m + 29) he.2.1 39 0 hc

end SchurFormal.SamplerWordPairVM
