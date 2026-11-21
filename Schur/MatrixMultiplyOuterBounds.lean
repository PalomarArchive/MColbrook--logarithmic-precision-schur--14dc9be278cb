module
public import Schur.MatrixMultiplyEntryBounds
public import Schur.MatrixMultiplyRows
public section
namespace SchurFormal.MultiplyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem columnsAfter_sharp_naturals (b n a c out i j k M : ℕ)
    (s : MachineState multiplyProgram) (hNat:∀r,s.naturals r≤M)
    (hn:n≤M) (hi:i<n) (hk:j+k≤n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀r,(columnsAfter b n a c out i j s k).naturals r≤M := by
  induction k generalizing s j with
  | zero=>exact hNat
  | succ k ih=>
    exact ih (j+1) (entryAfter b n a c out i j s)
      (entryAfter_sharp_naturals s b n a c out i j M hNat hn hi (by omega) hc hout)
      (by omega)

theorem columns_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out i j k M : ℕ) (s : MachineState multiplyProgram)
    (h:EntryReady s b n a c out i j) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hi:i<n) (hk:j+k≤n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀t,t≤(24*n+13)*k → ∀r,(runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  have hh:=indexedLoop_prefix_naturals A tape
    (fun state col=>entryAfter b n a c out i col state) (fun _=>24*n+13)
    (fun col state=>EntryReady state b n a c out i col) n M (M^(2^24))
    (Nat.le_self_pow (by decide) M)
    (by intro col state hcol hr;exact entry_steps A tape state b n a c out i col hr hcol)
    (by intro col state hcol hr;exact entryAfter_ready b n a c out i col state hr)
    (by
      intro col state hcol hr hN
      have hn:n≤M:=by rw [←hr.order];exact hN 0
      exact entryAfter_sharp_naturals state b n a c out i col M hN hn hi hcol hc hout)
    (by
      intro col state hcol hr hN
      exact entry_prefix_naturals A tape state b n a c out i col M hr hM hN hi hcol hc hout)
    s j k hk h hNat
  simpa only [indexedLoopCost_constant] using hh

theorem startRowState_sharp_naturals (s : MachineState multiplyProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(startRowState s).naturals r≤M := by
  intro r
  simp only [startRowState,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem finishRowState_sharp_naturals (s : MachineState multiplyProgram) (i n M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hi:i<n) (hn:n≤M) :
    ∀r,(finishRowState s i).naturals r≤M := by
  intro r
  simp only [finishRowState,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem rowAfter_sharp_naturals (b n a c out i M : ℕ)
    (s : MachineState multiplyProgram) (hNat:∀r,s.naturals r≤M)
    (hn:n≤M) (hi:i<n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀r,(rowAfter b n a c out i s).naturals r≤M := by
  exact finishRowState_sharp_naturals
    (columnsAfter b n a c out i 0 (startRowState s) n) i n M
    (columnsAfter_sharp_naturals b n a c out i 0 n M (startRowState s)
      (startRowState_sharp_naturals s M hNat) hn hi (by omega) hc hout) hi hn

theorem row_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out i M : ℕ) (s : MachineState multiplyProgram)
    (h:RowReady s b n a c out i) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hi:i<n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀t,t≤(24*n+13)*n+4 → ∀r,
      (runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  let p:=startRowState s
  let z:=columnsAfter b n a c out i 0 p n
  have hn:n≤M:=by rw [←h.order];exact hNat 0
  have hPNat:=startRowState_sharp_naturals s M hNat
  have hReady:=start_row_ready s b n a c out i h
  have hZNat:=columnsAfter_sharp_naturals b n a c out i 0 n M p
    hPNat hn hi (by omega) hc hout
  have hStart:=start_row_steps A tape s b n a c out i h hi
  have hCols:=columns_steps A tape b n a c out i 0 n p hReady (by omega)
  have hToZ:runFrom multiplyProgram A tape s (2+(24*n+13)*n)=z:=by
    rw [runFrom_add,hStart,hCols]
  have hSmall (u:MachineState multiplyProgram) (hU:∀r,u.naturals r≤M) :
      ∀t,t≤2 → ∀r,(runFrom multiplyProgram A tape u t).naturals r≤M^(2^24):=by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape u M 2 hM
      (multiply_literal_bound M hM) hU t ht r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hFirst:=prefix_naturals_append A tape s p 2 ((24*n+13)*n) (M^(2^24))
    hStart (hSmall s hNat)
    (columns_prefix_naturals A tape b n a c out i 0 n M p hReady hM hPNat hi (by omega) hc hout)
  have hAll:=prefix_naturals_append A tape s z (2+(24*n+13)*n) 2 (M^(2^24))
    hToZ hFirst (hSmall z hZNat)
  intro t ht r
  exact hAll t (by omega) r

theorem rowsAfter_sharp_naturals (b n a c out i k M : ℕ)
    (s : MachineState multiplyProgram) (hNat:∀r,s.naturals r≤M)
    (hn:n≤M) (hk:i+k≤n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀r,(rowsAfter b n a c out i s k).naturals r≤M := by
  induction k generalizing s i with
  | zero=>exact hNat
  | succ k ih=>
    exact ih (i+1) (rowAfter b n a c out i s)
      (rowAfter_sharp_naturals b n a c out i M s hNat hn (by omega) hc hout) (by omega)

theorem rows_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out i k M : ℕ) (s : MachineState multiplyProgram)
    (h:RowReady s b n a c out i) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hk:i+k≤n) (hc:c+2*n*n≤M) (hout:out+2*n*n≤M) :
    ∀t,t≤((24*n+13)*n+4)*k → ∀r,
      (runFrom multiplyProgram A tape s t).naturals r≤M^(2^24) := by
  have hh:=indexedLoop_prefix_naturals A tape
    (fun state row=>rowAfter b n a c out row state) (fun _=>(24*n+13)*n+4)
    (fun row state=>RowReady state b n a c out row) n M (M^(2^24))
    (Nat.le_self_pow (by decide) M)
    (by intro row state hrow hr;exact row_steps A tape b n a c out row state hr hrow)
    (by intro row state hrow hr;exact rowAfter_ready b n a c out row state hr)
    (by
      intro row state hrow hr hN
      have hn:n≤M:=by rw [←hr.order];exact hN 0
      exact rowAfter_sharp_naturals b n a c out row M state hN hn hrow hc hout)
    (by
      intro row state hrow hr hN
      exact row_prefix_naturals A tape b n a c out row M state hr hM hN hrow hc hout)
    s i k hk h hNat
  simpa only [indexedLoopCost_constant] using hh

end SchurFormal.MultiplyVM

