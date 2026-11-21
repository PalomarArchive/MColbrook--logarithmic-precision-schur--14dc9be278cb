module

public import Schur.SubroutineFrame
public import Schur.RandomWordFinish

/-! Execution of the actual finite uniform-word routine after relocation
into a caller. The native word and endpoint refer to the same physical
contiguous tape segment. -/

public section
namespace SchurFormal.RandomWordVM
open SchurFormal.Operational
set_option autoImplicit false

theorem word_linked_return {P : Program} (e : SubroutineEmbedding wordProgram P)
    (hactive : ∀ pc, pc ≠ 15 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState P) (start m b : ℕ)
    (hpc : s.pc = e.labels 0) (hs : s.status = .running)
    (hm : s.naturals (e.naturals 3) = m)
    (hused : s.usedBits = start) (hcap : start + m ≤ cap)
    (hb : 2 ≤ b) (hmb : m ≤ b) (hp : s.precision = some b) :
    let final := runFrom P A tape s (5 * m + 10)
    final.pc = e.labels 15 ∧ final.status = .running ∧
      final.precision = some b ∧ final.usedBits = start + m ∧
      final.memory = s.memory ∧ final.naturals (e.naturals 3) = m ∧
      final.naturals (e.naturals 5) = readWord tape start m ∧
      realValue (final.reals (e.reals 0)) =
        (readWord tape start m : ℝ) / (2 : ℝ) ^ m := by
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huM : u.naturals 3 = m := hm
  have huUsed : u.usedBits = start := hused
  have huP : u.precision = some b := hp
  have hstart : StateRelation e.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  have hprefix := word_sample_prefix_active A tape u start m b
    huPc huS huM huUsed hcap hb huP
  have he := runFrom_subroutine e A tape u s hstart (5 * m + 10)
    (fun i hi _ => hactive _ (hprefix i hi))
  have hret := word_sample_return_steps A tape u start m b
    huPc huS huM huUsed hcap hb huP
  have hready := wordAfter_ready tape start m (wordInitialize u)
    (word_initialize_ready u m huS huM) m
  have hframe := wordAfter_frame tape start (wordInitialize u) m
  have hpcsrc : (runFrom wordProgram A tape u (5 * m + 10)).pc = 15 := by
    rw [hret]
    rfl
  have hssrc : (runFrom wordProgram A tape u (5 * m + 10)).status = .running := by
    rw [hret]
    exact word_sample_return_status tape start m b u huS huM
  have hpsrc : (runFrom wordProgram A tape u (5 * m + 10)).precision = some b := by
    rw [hret]
    exact hframe.2.2.1.trans huP
  have hbsrc : (runFrom wordProgram A tape u (5 * m + 10)).usedBits = start + m := by
    rw [hret]
    exact word_sample_return_used tape start m b u huUsed
  have hmsrc : (runFrom wordProgram A tape u (5 * m + 10)).memory = s.memory := by
    rw [hret]
    exact hframe.2.1
  have hwsrc : (runFrom wordProgram A tape u (5 * m + 10)).naturals 5 =
      readWord tape start m := by
    rw [hret]
    exact hready.word
  have hwidth : (runFrom wordProgram A tape u (5 * m + 10)).naturals 3 = m := by
    rw [hret]
    exact hready.width
  have hvalue : realValue ((runFrom wordProgram A tape u (5 * m + 10)).reals 0) =
      (readWord tape start m : ℝ) / (2 : ℝ) ^ m := by
    rw [hret]
    exact word_finish_value tape start m b hb hmb _
  refine ⟨he.1.trans (congrArg e.labels hpcsrc),
    he.2.2.2.2.2.2.trans hssrc, he.2.2.2.2.1.trans hpsrc,
    he.2.2.2.2.2.1.trans hbsrc, he.2.2.2.1.trans hmsrc,
    (he.2.2.1 3).trans hwidth, (he.2.2.1 5).trans hwsrc,
    (congrArg realValue (he.2.1 0)).trans hvalue⟩


theorem word_linked_outside_frame {P : Program} (e : SubroutineEmbedding wordProgram P)
    (hactive : ∀ pc, pc ≠ 15 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState P) (start m b : ℕ)
    (hpc : s.pc = e.labels 0) (hs : s.status = .running)
    (hm : s.naturals (e.naturals 3) = m)
    (hused : s.usedBits = start) (hcap : start + m ≤ cap)
    (hb : 2 ≤ b) (hp : s.precision = some b) :
    (∀ r, (∀ i, e.reals i ≠ r) →
      (runFrom P A tape s (5 * m + 10)).reals r = s.reals r) ∧
    (∀ r, (∀ i, e.naturals i ≠ r) →
      (runFrom P A tape s (5 * m + 10)).naturals r = s.naturals r) := by
  let u := projectState e.toRegisterEmbedding 0 s
  have huPc : u.pc = 0 := rfl
  have huS : u.status = .running := hs
  have huM : u.naturals 3 = m := hm
  have huUsed : u.usedBits = start := hused
  have huP : u.precision = some b := hp
  have hstart : StateRelation e.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  have hprefix := word_sample_prefix_active A tape u start m b
    huPc huS huM huUsed hcap hb huP
  have ha : ∀ i < 5 * m + 10, e.active (runFrom wordProgram A tape u i).pc :=
    fun i hi => hactive _ (hprefix i hi)
  exact ⟨fun r hr => subroutine_real_frame e A tape u s hstart _ ha r hr,
    fun r hr => subroutine_natural_frame e A tape u s hstart _ ha r hr⟩


end SchurFormal.RandomWordVM
