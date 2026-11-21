module
public import Schur.MaskProgram
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.MaskVM
open SchurFormal.Operational NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false

theorem mask_literal_bound (M : ℕ) (hM : 2 ≤ M) : NativeLiteralBound maskProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [maskProgram] at hc <;> cases hc <;> omega

theorem columnAfter_naturals (s : MachineState maskProgram) (n base i j leader M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hi : i < n) (hj : j < n)
    (hn : n ≤ M) (hcap : base+2*n*n ≤ M) :
    ∀r,(columnAfter s n base i j leader).naturals r ≤ M := by
  have hb := MultiplyVM.address_bounds (base:=base) hi hj
  intro r
  by_cases hm : j < leader <;> simp only [columnAfter,hm,ite_true,ite_false,Function.update_apply]
  all_goals split_ifs <;> first | omega | exact h r

theorem columnsAfter_naturals (s : MachineState maskProgram) (n base i j leader k M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hi : i < n) (hj : j+k ≤ n)
    (hn : n ≤ M) (hcap : base+2*n*n ≤ M) :
    ∀r,(columnsAfter s n base i j leader k).naturals r ≤ M := by
  induction k generalizing s j with
  | zero => exact h
  | succ k ih =>
    exact ih (columnAfter s n base i j leader) (j+1)
      (columnAfter_naturals s n base i j leader M h hi (by omega) hn hcap) (by omega)

theorem columns_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base i j leader k M : ℕ)
    (hr : ColumnReady s n base i j leader) (hM : 2 ≤ M)
    (h : ∀r,s.naturals r ≤ M) (hi : i < n) (hj : j+k ≤ n)
    (hn : n ≤ M) (hcap : base+2*n*n ≤ M) :
    ∀t,t ≤ 10*k → ∀r,(runFrom maskProgram A tape s t).naturals r ≤ M^(2^10) := by
  have hMB : M ≤ M^(2^10) := Nat.le_self_pow (by positivity) M
  have hh := indexedLoop_prefix_naturals A tape
    (fun state index => columnAfter state n base i index leader)
    (fun _ => 10) (fun index state => ColumnReady state n base i index leader)
    n M (M^(2^10)) hMB
    (by intro index state hx hr; exact column_steps A tape state n base i index leader hr hx)
    (by intro index state hx hr; exact columnAfter_ready state n base i index leader hr)
    (by intro index state hx hr hs; exact columnAfter_naturals state n base i index leader M hs hi hx hn hcap)
    (by
      intro index state hx hr hs
      exact runFrom_prefix_naturals_bound A tape state M 10 hM (mask_literal_bound M hM) hs)
    s j k hj hr h
  simpa only [indexedLoopCost_constant] using hh

theorem rowStartAfter_naturals (s : MachineState maskProgram) (marker i M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hi : i ≤ M) (hcap : marker+i ≤ M) :
    ∀r,(rowStartAfter s marker i).naturals r ≤ M := by
  intro r
  by_cases hm : realValue (s.memory (marker+i))=0 <;>
    simp only [rowStartAfter,hm,ite_true,ite_false,Function.update_apply]
  all_goals split_ifs <;> first | omega | exact h r

theorem rowAfter_naturals (s : MachineState maskProgram) (n base marker i leader M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hi : i < n) (hn : n ≤ M)
    (hcap : base+2*n*n ≤ M) (hmarker : marker+n ≤ M) :
    ∀r,(rowAfter s n base marker i leader).naturals r ≤ M := by
  have ht := rowStartAfter_naturals s marker i M h (by omega) (by omega)
  have hc := columnsAfter_naturals (rowStartAfter s marker i) n base i 0
    (nextLeader s.memory marker i leader) n M ht hi (by omega) hn hcap
  intro r
  change (Function.update (columnsAfter (rowStartAfter s marker i) n base i 0
    (nextLeader s.memory marker i leader) n).naturals 8 (i+1)) r ≤ M
  simp only [Function.update_apply]
  split_ifs <;> first | omega | exact hc r

theorem row_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base marker i leader M : ℕ)
    (hr : RowReady s n base marker i leader) (hM : 2 ≤ M)
    (h : ∀r,s.naturals r ≤ M) (hi : i < n) (hn : n ≤ M)
    (hcap : base+2*n*n ≤ M) (hmarker : marker+n ≤ M) :
    ∀t,t ≤ 10*n+8 → ∀r,(runFrom maskProgram A tape s t).naturals r ≤ M^(2^10) := by
  let start := rowStartAfter s marker i
  let leader' := nextLeader s.memory marker i leader
  let finish := columnsAfter start n base i 0 leader' n
  have hStart := row_start_steps A tape s n base marker i leader hr hi
  have hReady := row_start_ready s n base marker i leader hr
  have hStartNat := rowStartAfter_naturals s marker i M h (by omega) (by omega)
  have hFirst : ∀t,t ≤ 6 → ∀r,(runFrom maskProgram A tape s t).naturals r ≤ M^(2^10) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape s M 6 hM (mask_literal_bound M hM) h t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hMiddle := columns_prefix_naturals A tape start n base i 0 leader' n M hReady hM hStartNat
    hi (by omega) hn hcap
  have hBoth := prefix_naturals_append A tape s start 6 (10*n) (M^(2^10)) hStart hFirst hMiddle
  have hCols : runFrom maskProgram A tape start (10*n)=finish :=
    columns_steps A tape start n base i 0 leader' n hReady (by omega)
  have hToFinish : runFrom maskProgram A tape s (6+10*n)=finish := by
    rw [MultiplyVM.runFrom_add,hStart,hCols]
  have hFinishNat := columnsAfter_naturals start n base i 0 leader' n M hStartNat hi (by omega) hn hcap
  have hLast : ∀t,t ≤ 2 → ∀r,(runFrom maskProgram A tape finish t).naturals r ≤ M^(2^10) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape finish M 2 hM (mask_literal_bound M hM)
      hFinishNat t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hAll := prefix_naturals_append A tape s finish (6+10*n) 2 (M^(2^10)) hToFinish hBoth hLast
  intro t ht r
  exact hAll t (by omega) r

theorem rowsAfter_naturals (s : MachineState maskProgram) (n base marker i leader k M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hi : i+k ≤ n) (hn : n ≤ M)
    (hcap : base+2*n*n ≤ M) (hmarker : marker+n ≤ M) :
    ∀r,(rowsAfter s n base marker i leader k).naturals r ≤ M := by
  induction k generalizing s i leader with
  | zero => exact h
  | succ k ih =>
    exact ih (rowAfter s n base marker i leader) (i+1) (nextLeader s.memory marker i leader)
      (rowAfter_naturals s n base marker i leader M h (by omega) hn hcap hmarker) (by omega)

theorem rows_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (n base marker i leader k M : ℕ)
    (hr : RowReady s n base marker i leader) (hM : 2 ≤ M)
    (h : ∀r,s.naturals r ≤ M) (hi : i+k ≤ n) (hn : n ≤ M)
    (hcap : base+2*n*n ≤ M) (hmarker : marker+n ≤ M) :
    ∀t,t ≤ (10*n+8)*k → ∀r,(runFrom maskProgram A tape s t).naturals r ≤ M^(2^10) := by
  induction k generalizing s i leader with
  | zero =>
    intro t ht r
    have he : t=0 := by omega
    subst t
    exact (h r).trans (Nat.le_self_pow (by positivity) M)
  | succ k ih =>
    have hFirst := row_prefix_naturals A tape s n base marker i leader M hr hM h (by omega) hn hcap hmarker
    have hNext := rowAfter_ready s n base marker i leader hr
    have hNextNat := rowAfter_naturals s n base marker i leader M h (by omega) hn hcap hmarker
    have hRest := ih (rowAfter s n base marker i leader) (i+1) (nextLeader s.memory marker i leader)
      hNext hNextNat (by omega)
    have hAll := prefix_naturals_append A tape s (rowAfter s n base marker i leader)
      (10*n+8) ((10*n+8)*k) (M^(2^10))
      (row_steps A tape s n base marker i leader hr (by omega)) hFirst hRest
    intro t ht r
    exact hAll t (by simpa only [Nat.mul_succ,Nat.add_comm] using ht) r

theorem setupAfter_naturals (s : MachineState maskProgram) (M : ℕ)
    (hM : 2 ≤ M) (h : ∀r,s.naturals r ≤ M) :
    ∀r,(setupAfter s).naturals r ≤ M := by
  intro r
  simp only [setupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem mask_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (b n base marker M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b)
    (hnReg : s.naturals 0=n) (hbase : s.naturals 3=base) (hmark : s.naturals 4=marker)
    (hM : 2 ≤ M) (h : ∀r,s.naturals r ≤ M)
    (hcap : base+2*n*n ≤ M) (hmarker : marker+n ≤ M) :
    ∀t,t ≤ (10*n+8)*n+7 → ∀r,(runFrom maskProgram A tape s t).naturals r ≤ M^(2^10) := by
  let start := setupAfter s
  let finish := rowsAfter start n base marker 0 0 n
  have hn : n ≤ M := by rw [←hnReg]; exact h 0
  have hStart := setup_steps A tape s b hpc hs hb
  have hReady := setup_ready s n base marker hs hnReg hbase hmark
  have hStartNat := setupAfter_naturals s M hM h
  have hFirst : ∀t,t ≤ 6 → ∀r,(runFrom maskProgram A tape s t).naturals r ≤ M^(2^10) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape s M 6 hM (mask_literal_bound M hM) h t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hMiddle := rows_prefix_naturals A tape start n base marker 0 0 n M hReady hM hStartNat
    (by omega) hn hcap hmarker
  have hBoth := prefix_naturals_append A tape s start 6 ((10*n+8)*n) (M^(2^10)) hStart hFirst hMiddle
  have hRows : runFrom maskProgram A tape start ((10*n+8)*n)=finish :=
    rows_steps A tape start n base marker 0 0 n hReady (by omega)
  have hToFinish : runFrom maskProgram A tape s (6+(10*n+8)*n)=finish := by
    rw [MultiplyVM.runFrom_add,hStart,hRows]
  have hFinishNat := rowsAfter_naturals start n base marker 0 0 n M hStartNat (by omega) hn hcap hmarker
  have hLast : ∀t,t ≤ 1 → ∀r,(runFrom maskProgram A tape finish t).naturals r ≤ M^(2^10) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape finish M 1 hM (mask_literal_bound M hM)
      hFinishNat t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hAll := prefix_naturals_append A tape s finish (6+(10*n+8)*n) 1 (M^(2^10)) hToFinish hBoth hLast
  intro t ht r
  exact hAll t (by omega) r
end SchurFormal.MaskVM
