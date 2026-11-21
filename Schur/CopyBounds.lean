module
public import Schur.CopyIntervals
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.CopyVM
open SchurFormal.Operational NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false

theorem copy_literal_bound (M : ℕ) (hM : 2 ≤ M) : NativeLiteralBound copyProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [copyProgram] at hc <;> cases hc <;> omega

theorem setupAfter_naturals (s : MachineState copyProgram) (M : ℕ) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) : ∀ r,(setupAfter s).naturals r ≤ M := by
  intro r
  simp only [setupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem rowStartAfter_naturals (s : MachineState copyProgram) (M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) : ∀ r,(rowStartAfter s).naturals r ≤ M := by
  intro r
  simp only [rowStartAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem rowExitAfter_naturals (s : MachineState copyProgram) (rows i M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < rows) (hrows : rows ≤ M) :
    ∀ r,(rowExitAfter s i).naturals r ≤ M := by
  intro r
  simp only [rowExitAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem cfgEntryAfter_naturals (s : MachineState copyProgram) (c : Config) (i j M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < c.rows) (hj : j < c.cols)
    (hcols : c.cols ≤ M) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ r,(cfgEntryAfter s c i j).naturals r ≤ M := by
  have haddr := targetAddress_lt_end c i j 1 hi hj hstride
  have haddress : targetAddress c i j+1 ≤ M := by simpa only [Fin.val_one] using haddr.le.trans hend
  have hflat : c.targetStride*(c.targetRow+i)+(c.targetCol+j) ≤ M := by
    dsimp [targetAddress,MultiplyVM.address] at haddress
    omega
  intro r
  simp only [cfgEntryAfter,entryAfter,Function.update_apply]
  split_ifs <;> first | exact h r | omega | simpa only [targetAddress] using haddress

theorem columnsAfter_naturals (s : MachineState copyProgram) (c : Config) (i j k M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < c.rows) (hj : j+k ≤ c.cols)
    (hcols : c.cols ≤ M) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ r,(columnsAfter s c i j k).naturals r ≤ M := by
  induction k generalizing s j with
  | zero => exact h
  | succ k ih =>
    exact ih (cfgEntryAfter s c i j) (j+1)
      (cfgEntryAfter_naturals s c i j M h hi (by omega) hcols hstride hend) (by omega)

theorem rowAfter_naturals (s : MachineState copyProgram) (c : Config) (i M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < c.rows) (hrows : c.rows ≤ M) (hcols : c.cols ≤ M)
    (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ r,(rowAfter s c i).naturals r ≤ M := by
  exact rowExitAfter_naturals (columnsAfter (rowStartAfter s) c i 0 c.cols) c.rows i M
    (columnsAfter_naturals (rowStartAfter s) c i 0 c.cols M (rowStartAfter_naturals s M h)
      hi (by omega) hcols hstride hend) hi hrows

theorem rowsAfter_naturals (s : MachineState copyProgram) (c : Config) (i k M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i+k ≤ c.rows) (hrows : c.rows ≤ M) (hcols : c.cols ≤ M)
    (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ r,(rowsAfter s c i k).naturals r ≤ M := by
  induction k generalizing s i with
  | zero => exact h
  | succ k ih =>
    exact ih (rowAfter s c i) (i+1)
      (rowAfter_naturals s c i M h (by omega) hrows hcols hstride hend) (by omega)

theorem columns_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i j k M : ℕ)
    (hReady : CfgEntryReady s c i j) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < c.rows) (hj : j+k ≤ c.cols)
    (hcols : c.cols ≤ M) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ t,t ≤ 20*k → ∀ r,(runFrom copyProgram A tape s t).naturals r ≤ M^(2^20) := by
  have hMB : M ≤ M^(2^20) := Nat.le_self_pow (by positivity) M
  have hh := indexedLoop_prefix_naturals A tape (fun state col => cfgEntryAfter state c i col)
    (fun _ => 20) (fun col state => CfgEntryReady state c i col) c.cols M (M^(2^20)) hMB
    (by
      intro col state hc hr
      exact entry_steps A tape state c.rows c.cols c.source c.target
        c.sourceStride c.targetStride c.sourceRow c.sourceCol c.targetRow c.targetCol i col hr hc)
    (by intro col state hc hr; exact entryAfter_ready _ _ _ _ _ _ _ _ _ _ _ _ _ hr)
    (by intro col state hc hr hn; exact cfgEntryAfter_naturals state c i col M hn hi hc hcols hstride hend)
    (by intro col state hc hr hn; exact runFrom_prefix_naturals_bound A tape state M 20 hM (copy_literal_bound M hM) hn)
    s j k hj hReady h
  simpa only [indexedLoopCost_constant] using hh

theorem row_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i M : ℕ)
    (hReady : RowReady s c i) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < c.rows) (hcols : c.cols ≤ M)
    (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ t,t ≤ 20*c.cols+4 → ∀ r,(runFrom copyProgram A tape s t).naturals r ≤ M^(2^20) := by
  let start := rowStartAfter s
  let finish := columnsAfter start c i 0 c.cols
  have hStart := row_start_steps A tape s c i hReady hi
  have hStartReady := row_start_ready s c i hReady
  have hStartNat := rowStartAfter_naturals s M h
  have hFirst : ∀ t,t ≤ 2 → ∀ r,(runFrom copyProgram A tape s t).naturals r ≤ M^(2^20) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape s M 2 hM (copy_literal_bound M hM) h t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hMiddle := columns_prefix_naturals A tape start c i 0 c.cols M hStartReady hM hStartNat
    hi (by omega) hcols hstride hend
  have hBoth := prefix_naturals_append A tape s start 2 (20*c.cols) (M^(2^20)) hStart hFirst hMiddle
  have hRunMiddle : runFrom copyProgram A tape start (20*c.cols)=finish :=
    columns_steps A tape start c i 0 c.cols hStartReady (by omega)
  have hToFinish : runFrom copyProgram A tape s (2+20*c.cols)=finish := by
    rw [MultiplyVM.runFrom_add,hStart,hRunMiddle]
  have hFinishNat := columnsAfter_naturals start c i 0 c.cols M hStartNat hi (by omega) hcols hstride hend
  have hLast : ∀ t,t ≤ 2 → ∀ r,(runFrom copyProgram A tape finish t).naturals r ≤ M^(2^20) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape finish M 2 hM (copy_literal_bound M hM) hFinishNat t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hAll := prefix_naturals_append A tape s finish (2+20*c.cols) 2 (M^(2^20)) hToFinish hBoth hLast
  intro t ht r
  exact hAll t (by omega) r

theorem rows_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (i k M : ℕ)
    (hReady : RowReady s c i) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) (hi : i+k ≤ c.rows) (hrows : c.rows ≤ M) (hcols : c.cols ≤ M)
    (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ t,t ≤ (20*c.cols+4)*k → ∀ r,(runFrom copyProgram A tape s t).naturals r ≤ M^(2^20) := by
  have hMB : M ≤ M^(2^20) := Nat.le_self_pow (by positivity) M
  have hh := indexedLoop_prefix_naturals A tape (fun state row => rowAfter state c row)
    (fun _ => 20*c.cols+4) (fun row state => RowReady state c row) c.rows M (M^(2^20)) hMB
    (by intro row state hr hs; exact row_steps A tape state c row hs hr)
    (by intro row state hr hs; exact rowAfter_ready state c row hs)
    (by intro row state hr hs hn; exact rowAfter_naturals state c row M hn hr hrows hcols hstride hend)
    (by intro row state hr hs hn; exact row_prefix_naturals A tape state c row M hs hM hn hr hcols hstride hend)
    s i k hi hReady h
  simpa only [indexedLoopCost_constant] using hh

theorem copy_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState copyProgram) (c : Config) (M : ℕ)
    (hInputs : Inputs s c) (hpc : s.pc=0) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) (hstride : c.targetCol+c.cols ≤ c.targetStride)
    (hend : c.target+2*c.targetStride*(c.targetRow+c.rows) ≤ M) :
    ∀ t,t ≤ (20*c.cols+4)*c.rows+5 → ∀ r,(runFrom copyProgram A tape s t).naturals r ≤ M^(2^20) := by
  let start := setupAfter s
  let finish := rowsAfter start c 0 c.rows
  have hrows : c.rows ≤ M := by rw [← hInputs.rows]; exact h 3
  have hcols : c.cols ≤ M := by rw [← hInputs.cols]; exact h 4
  have hStart := setup_steps A tape s hpc hInputs.status
  have hStartReady := setup_ready s c hInputs
  have hStartNat := setupAfter_naturals s M hM h
  have hFirst : ∀ t,t ≤ 4 → ∀ r,(runFrom copyProgram A tape s t).naturals r ≤ M^(2^20) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape s M 4 hM (copy_literal_bound M hM) h t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hMiddle := rows_prefix_naturals A tape start c 0 c.rows M hStartReady hM hStartNat
    (by omega) hrows hcols hstride hend
  have hBoth := prefix_naturals_append A tape s start 4 ((20*c.cols+4)*c.rows) (M^(2^20)) hStart hFirst hMiddle
  have hRunMiddle : runFrom copyProgram A tape start ((20*c.cols+4)*c.rows)=finish :=
    rows_steps A tape start c 0 c.rows hStartReady (by omega)
  have hToFinish : runFrom copyProgram A tape s (4+(20*c.cols+4)*c.rows)=finish := by
    rw [MultiplyVM.runFrom_add,hStart,hRunMiddle]
  have hFinishNat := rowsAfter_naturals start c 0 c.rows M hStartNat (by omega) hrows hcols hstride hend
  have hLast : ∀ t,t ≤ 1 → ∀ r,(runFrom copyProgram A tape finish t).naturals r ≤ M^(2^20) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape finish M 1 hM (copy_literal_bound M hM) hFinishNat t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hAll := prefix_naturals_append A tape s finish (4+(20*c.cols+4)*c.rows) 1
    (M^(2^20)) hToFinish hBoth hLast
  intro t ht r
  exact hAll t (by omega) r
end SchurFormal.CopyVM
