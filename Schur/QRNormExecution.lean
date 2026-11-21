module

public import Schur.QRNormProgram
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRNormVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def normAfter (b base i : ℕ) (s : MachineState normProgram) :
    ℕ → MachineState normProgram
  | 0 => s
  | k+1 => normIteration (normAfter b base i s k) b base (i+k)

theorem norm_after_ready (s : MachineState normProgram) (b width base i : ℕ)
    (h : NormReady s b width base i) (k : ℕ) :
    NormReady (normAfter b base i s k) b width base (i+k) := by
  induction k with
  | zero => simpa [normAfter] using h
  | succ k ih =>
    simpa only [normAfter, Nat.add_assoc] using
      norm_iteration_ready (normAfter b base i s k) b width base (i+k) ih

theorem norm_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base i k : ℕ)
    (h : NormReady s b width base i) (hbound : i+k ≤ width) :
    runFrom normProgram A tape s (11*k) = normAfter b base i s k := by
  revert hbound
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hbound
    rw [show 11*(k+1)=11*k+11 by omega, runFrom_add, ih (by omega)]
    exact norm_iteration_steps A tape (normAfter b base i s k) b width base (i+k)
      (norm_after_ready s b width base i h k) (by omega)

theorem norm_after_metadata (s : MachineState normProgram) (b base i k : ℕ) :
    (normAfter b base i s k).memory = s.memory ∧
      (normAfter b base i s k).precision = s.precision ∧
      (normAfter b base i s k).usedBits = s.usedBits := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih => exact ih

theorem norm_after_natural_frame (s : MachineState normProgram) (b base i k : ℕ)
    (r : Fin 9) (h5 : r ≠ 5) (h8 : r ≠ 8) :
    (normAfter b base i s k).naturals r = s.naturals r := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [normAfter, normIteration, h5, h8] using ih

@[expose] noncomputable def normScalarSum (b : ℕ) (f : ℕ → ℂ) (acc : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => acc
  | k+1 => qrRoundReal b (normScalarSum b f acc i k+qrRoundedAbsSq b (f (i+k)))

theorem norm_iteration_value (s : MachineState normProgram) (b base i : ℕ) :
    realValue ((normIteration s b base i).reals 0) =
      qrRoundReal b (realValue (s.reals 0)+
        qrRoundedAbsSq b (normMemoryVector s.memory base i)) := by
  simp [normIteration, qrRoundReal, qrRoundedAbsSq, normMemoryVector, pow_two]

theorem norm_after_value (s : MachineState normProgram) (b base i k : ℕ) (acc : ℝ)
    (hacc : realValue (s.reals 0) = acc) :
    realValue ((normAfter b base i s k).reals 0) =
      normScalarSum b (normMemoryVector s.memory base) acc i k := by
  induction k with
  | zero => simpa [normAfter, normScalarSum] using hacc
  | succ k ih =>
    simp only [normAfter, norm_iteration_value, normScalarSum]
    rw [ih, (norm_after_metadata s b base i k).1]

theorem normScalarSum_zero_reverse (b : ℕ) (f : ℕ → ℂ) (k : ℕ) :
    normScalarSum b f 0 0 k = qrNormSqAux b ((List.range k).map f).reverse := by
  induction k with
  | zero => simp [normScalarSum, qrNormSqAux]
  | succ k ih =>
    simp [normScalarSum, List.range_succ, List.map_append, List.reverse_append,
      qrNormSqAux, ih]

@[expose] noncomputable def normReturn (s : MachineState normProgram) (b : ℕ) :
    MachineState normProgram :=
  { s with
    pc := 16
    reals := Function.update s.reals 6 (roundBits b (Real.sqrt (realValue (s.reals 0)))) }

theorem norm_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base i : ℕ)
    (h : NormReady s b width base i) (hi : width ≤ i)
    (hnonneg : 0 ≤ realValue (s.reals 0)) :
    runFrom normProgram A tape s 2 = normReturn s b := by
  apply norm_state_ext
  all_goals simp [runFrom, transition, normProgram, h.pc, h.status, h.precision,
    h.width, h.index, not_lt.mpr hi, not_lt.mpr hnonneg, normReturn]

theorem norm_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 3 = width) (ha : s.naturals 4 = base) :
    let final := runFrom normProgram A tape s (11*width+6)
    final.pc = 16 ∧ final.status = .running ∧ final.precision = some b ∧
      final.memory = s.memory ∧ final.usedBits = s.usedBits ∧
      realValue (final.reals 6) =
        qrRoundedNorm b ((List.range width).map (normMemoryVector s.memory base)) := by
  let p := normInitialize s b
  have hready := norm_initialize_ready s b width base hs hp hm ha
  have hzero : realValue (p.reals 0) = 0 := by
    simp [p, normInitialize, roundBits, realValue, floatZero]
  let q := normAfter b base 0 p width
  have qr := norm_after_ready p b width base 0 hready width
  have qm := norm_after_metadata p b base 0 width
  have qsum : realValue (q.reals 0) =
      qrNormSqAux b ((List.range width).map (normMemoryVector s.memory base)).reverse := by
    have hv := norm_after_value p b base 0 width 0 hzero
    rw [normScalarSum_zero_reverse] at hv
    exact hv
  have qpos : 0 ≤ realValue (q.reals 0) := by
    rw [qsum]
    exact qrNormSqAux_nonneg b hb _
  have hfinish := norm_return_steps A tape q b width base (0+width) qr (by omega) qpos
  change (runFrom normProgram A tape s (11*width+6)).pc = 16 ∧ _
  rw [show 11*width+6 = 4+(11*width+2) by omega, runFrom_add,
    norm_initialize_steps A tape s b hpc hs hp, runFrom_add,
    norm_loop_steps A tape p b width base 0 width hready (by omega), hfinish]
  have hp' : q.precision = some b := qm.2.1.trans hp
  have hmem : q.memory = s.memory := qm.1
  have hbits : q.usedBits = s.usedBits := qm.2.2
  have hval : realValue ((normReturn q b).reals 6) =
      qrRoundedNorm b ((List.range width).map (normMemoryVector s.memory base)) := by
    change qrRoundReal b (Real.sqrt (realValue (q.reals 0))) = _
    rw [qsum]
    rfl
  exact ⟨rfl, qr.status, hp', hmem, hbits, hval⟩

theorem norm_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 3 = width) (ha : s.naturals 4 = base) :
    ∀ i < 11*width+6, (runFrom normProgram A tape s i).pc ≠ 16 := by
  have he := norm_evaluate_entry A tape s b width base hb hpc hs hp hm ha
  exact runFrom_prefix_avoids_halt A tape s (11*width+6) he.2.1 16 0 rfl

theorem norm_steps_bound (width : ℕ) : 11*width+6 ≤ 17*(width+1) := by omega


theorem normProgram_inputFree : InputFree normProgram := by
  intro pc
  fin_cases pc <;> trivial

theorem norm_actual_error {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 3 = width) (ha : s.naturals 4 = base)
    (hsmall : (width : ℝ)*roundingUnit b ≤ 1/4) :
    |realValue ((runFrom normProgram A tape s (11*width+6)).reals 6) -
      Real.sqrt (qrExactNormSq ((List.range width).map (normMemoryVector s.memory base)))| ≤
      16*(width : ℝ)*roundingUnit b*
        Real.sqrt (qrExactNormSq ((List.range width).map (normMemoryVector s.memory base))) := by
  have he := norm_evaluate_entry A tape s b width base hb hpc hs hp hm ha
  rw [he.2.2.2.2.2]
  have hlen : (((List.range width).map (normMemoryVector s.memory base)).length : ℝ) *
      roundingUnit b ≤ 1/4 := by
    simpa only [List.length_map, List.length_range] using hsmall
  simpa only [List.length_map, List.length_range] using
    qrRoundedNorm_error b hb ((List.range width).map (normMemoryVector s.memory base)) hlen


theorem norm_entry_eq_zero_iff {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base : ℕ) (hb : 2 ≤ b)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 3 = width) (ha : s.naturals 4 = base) :
    realValue ((runFrom normProgram A tape s (11*width+6)).reals 6) = 0 ↔
      ∀ i < width, normMemoryVector s.memory base i = 0 := by
  have he := norm_evaluate_entry A tape s b width base hb hpc hs hp hm ha
  rw [he.2.2.2.2.2, qrRoundedNorm_eq_zero_iff b hb]
  constructor
  · intro h i hi
    exact h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro h z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact h i (List.mem_range.mp hi)

end SchurFormal.QRNormVM
