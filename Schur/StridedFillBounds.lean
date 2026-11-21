module
public import Schur.StridedFillProgram
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.StridedFillVM
open SchurFormal.Operational NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false

theorem stridedFill_literal_bound (M : ℕ) (hM : 2 ≤ M) : NativeLiteralBound stridedFillProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [stridedFillProgram] at hc <;> cases hc <;> omega

theorem setupAfter_naturals (s : MachineState stridedFillProgram) (M : ℕ) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) : ∀ r,(setupAfter s).naturals r ≤ M := by
  intro r
  simp only [setupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem stepAfter_naturals (s : MachineState stridedFillProgram) (count base stride i M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < count) (hcount : count ≤ M)
    (hcap : base+stride*count ≤ M) : ∀ r,(stepAfter s base stride i).naturals r ≤ M := by
  have hmul := Nat.mul_le_mul_left stride hi.le
  intro r
  simp only [stepAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem loopAfter_naturals (s : MachineState stridedFillProgram) (count base stride i k M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i+k ≤ count) (hcount : count ≤ M)
    (hcap : base+stride*count ≤ M) : ∀ r,(loopAfter s base stride i k).naturals r ≤ M := by
  induction k generalizing s i with
  | zero => exact h
  | succ k ih =>
    exact ih (stepAfter s base stride i) (i+1)
      (stepAfter_naturals s count base stride i M h (by omega) hcount hcap) (by omega)

theorem loop_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride i k M : ℕ)
    (hReady : Ready s count base stride i) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) (hi : i+k ≤ count) (hcount : count ≤ M)
    (hcap : base+stride*count ≤ M) :
    ∀ t,t ≤ 5*k → ∀ r,(runFrom stridedFillProgram A tape s t).naturals r ≤ M^(2^5) := by
  have hMB : M ≤ M^(2^5) := Nat.le_self_pow (by positivity) M
  have hh := indexedLoop_prefix_naturals A tape (fun state index => stepAfter state base stride index)
    (fun _ => 5) (fun index state => Ready state count base stride index) count M (M^(2^5)) hMB
    (by intro index state hi hr; exact step_steps A tape state count base stride index hr hi)
    (by intro index state hi hr; exact stepAfter_ready state count base stride index hr)
    (by intro index state hi hr hn; exact stepAfter_naturals state count base stride index M hn hi hcount hcap)
    (by
      intro index state hi hr hn
      exact runFrom_prefix_naturals_bound A tape state M 5 hM
        (stridedFill_literal_bound M hM) hn)
    s i k hi hReady h
  simpa only [indexedLoopCost_constant] using hh

theorem fill_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState stridedFillProgram) (count base stride M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count)
    (hb : s.naturals 4=base) (hstride : s.naturals 5=stride)
    (hM : 2 ≤ M) (h : ∀ r,s.naturals r ≤ M) (hcap : base+stride*count ≤ M) :
    ∀ t,t ≤ 5*count+3 → ∀ r,(runFrom stridedFillProgram A tape s t).naturals r ≤ M^(2^5) := by
  let start := setupAfter s
  let finish := loopAfter start base stride 0 count
  have hcount : count ≤ M := by rw [← hc]; exact h 3
  have hStart := setup_steps A tape s hpc hs
  have hReady := setup_ready s count base stride hs hc hb hstride
  have hStartNat := setupAfter_naturals s M hM h
  have hFirst : ∀ t,t ≤ 2 → ∀ r,(runFrom stridedFillProgram A tape s t).naturals r ≤ M^(2^5) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape s M 2 hM (stridedFill_literal_bound M hM) h t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hMiddle := loop_prefix_naturals A tape start count base stride 0 count M hReady hM hStartNat
    (by omega) hcount hcap
  have hBoth := prefix_naturals_append A tape s start 2 (5*count) (M^(2^5)) hStart hFirst hMiddle
  have hRunMiddle : runFrom stridedFillProgram A tape start (5*count)=finish :=
    loop_steps A tape start count base stride 0 count hReady (by omega)
  have hToFinish : runFrom stridedFillProgram A tape s (2+5*count)=finish := by
    rw [MultiplyVM.runFrom_add,hStart,hRunMiddle]
  have hFinishNat := loopAfter_naturals start count base stride 0 count M hStartNat (by omega) hcount hcap
  have hLast : ∀ t,t ≤ 1 → ∀ r,(runFrom stridedFillProgram A tape finish t).naturals r ≤ M^(2^5) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape finish M 1 hM (stridedFill_literal_bound M hM) hFinishNat t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hAll := prefix_naturals_append A tape s finish (2+5*count) 1 (M^(2^5)) hToFinish hBoth hLast
  intro t ht r
  exact hAll t (by omega) r
end SchurFormal.StridedFillVM
