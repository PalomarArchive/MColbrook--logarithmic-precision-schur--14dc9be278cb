module
public import Schur.QRNormExecution
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRNormVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem norm_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound normProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [normProgram] at hc <;> cases hc <;> omega

theorem norm_initialized_naturals (s : MachineState normProgram) (b M : ℕ)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) :
    ∀ r,(normInitialize s b).naturals r≤M := by
  intro r
  simp only [normInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem norm_iteration_naturals (s : MachineState normProgram) (b width base i M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) (hi : i<width) (hbase : base+2*width+1≤M) :
    ∀ r,(normIteration s b base i).naturals r≤M := by
  intro r
  simp only [normIteration,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem norm_after_naturals (s : MachineState normProgram) (b width base i k M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) (hi : i+k≤width) (hbase : base+2*width+1≤M) :
    ∀ r,(normAfter b base i s k).naturals r≤M := by
  induction k with
  | zero => exact hNat
  | succ k ih =>
    exact norm_iteration_naturals _ b width base (i+k) M (ih (by omega)) (by omega) hbase

theorem norm_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base i k M : ℕ)
    (h : NormReady s b width base i) (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hi : i+k≤width) (hbase : base+2*width+1≤M) :
    ∀ t,t≤11*k → ∀ r,(runFrom normProgram A tape s t).naturals r≤M^(2^11) := by
  intro t ht r
  let q := t/11
  let rem := t%11
  have hq : q≤k := by dsimp [q];omega
  have hrem : rem≤11 := by dsimp [rem];omega
  have he : t=11*q+rem := by dsimp [q,rem];omega
  have hb := norm_after_naturals s b width base i q M hNat (by omega) hbase
  have hr := norm_loop_steps A tape s b width base i q h (by omega)
  rw [he,runFrom_add,hr]
  exact runFrom_prefix_naturals_bound A tape _ M 11 hM
    (norm_literal_bound M hM) hb rem hrem r

theorem norm_return_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base i : ℕ)
    (h : NormReady s b width base i) (hi : width ≤ i) :
    (runFrom normProgram A tape s 2).naturals=s.naturals := by
  by_cases hn : realValue (s.reals 0)<0
  · simp [runFrom,transition,normProgram,h.pc,h.status,h.precision,h.width,h.index,
      not_lt.mpr hi,hn]
  · simp [runFrom,transition,normProgram,h.pc,h.status,h.precision,h.width,h.index,
      not_lt.mpr hi,hn]

theorem norm_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=width) (ha : s.naturals 4=base)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hbase : base+2*width+1≤M) :
    (∀ r,(runFrom normProgram A tape s (11*width+6)).naturals r≤M) ∧
      ∀ t,t≤11*width+6 → ∀ r,(runFrom normProgram A tape s t).naturals r≤M^(2^11) := by
  let pre := normInitialize s b
  let mid := normAfter b base 0 pre width
  have hInit := norm_initialize_steps A tape s b hpc hs hp
  have hPre := norm_initialized_naturals s b M hM hNat
  have hReady := norm_initialize_ready s b width base hs hp hm ha
  have hRun := norm_loop_steps A tape pre b width base 0 width hReady (by omega)
  have hMid := norm_after_naturals pre b width base 0 width M hPre (by omega) hbase
  have hr := norm_after_ready pre b width base 0 hReady width
  have hLastReset := norm_return_naturals A tape mid b width base (0+width) hr (by omega)
  have hEnd : runFrom normProgram A tape s (11*width+6)=runFrom normProgram A tape mid 2 := by
    rw [show 11*width+6=4+(11*width+2) by omega,runFrom_add,hInit,runFrom_add,hRun]
  constructor
  · intro r
    rw [hEnd,hLastReset]
    exact hMid r
  · have hFirst : ∀ t,t≤4 → ∀ r,(runFrom normProgram A tape s t).naturals r≤M^(2^11) := by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 4 hM (norm_literal_bound M hM)
        hNat t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hLoop := norm_loop_prefix_naturals A tape pre b width base 0 width M
      hReady hM hPre (by omega) hbase
    have hLast : ∀ t,t≤2 → ∀ r,(runFrom normProgram A tape mid t).naturals r≤M^(2^11) := by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape mid M 2 hM (norm_literal_bound M hM)
        hMid t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hRest := prefix_naturals_append A tape pre mid (11*width) 2 (M^(2^11))
      hRun hLoop hLast
    have hAll := prefix_naturals_append A tape s pre 4 (11*width+2) (M^(2^11))
      hInit hFirst hRest
    simpa only [show 4+(11*width+2)=11*width+6 by omega] using hAll

theorem norm_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base M : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=width) (ha : s.naturals 4=base)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hbase : base+2*width+1≤M) :
    ∀ t,∀ r,(runFrom normProgram A tape s t).naturals r≤M^(2^11) := by
  have h := norm_entry_natural_bounds A tape s b width base M hpc hs hp hm ha hM hNat hbase
  have hr := norm_evaluate_entry A tape s b width base hb hpc hs hp hm ha
  exact runFrom_bound_of_active_return A tape s _ _ 16 0 rfl hr.1 h.2

end SchurFormal.QRNormVM
