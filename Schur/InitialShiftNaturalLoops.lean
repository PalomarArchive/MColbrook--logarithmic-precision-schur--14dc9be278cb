module
public import Schur.InitialShiftNaturalBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem rows_natural_bounds {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap→Bool) (b m : ℕ) (horizontal : Bool) (src out i fuel M : ℕ)
    (s : MachineState shiftProgram) (h : RowReady s b m horizontal src out i)
    (hfit : i+fuel ≤ m) (hM : 2 ≤ M)
    (hNat : ∀r,s.naturals r ≤ M) (hEnd : out+2*m*m ≤ M) :
    (∀r,(rowsAfter b m horizontal src out fuel s).naturals r ≤ M) ∧
      (∀t,t ≤ (19*m+4)*fuel → ∀r,(runFrom shiftProgram A tape s t).naturals r ≤ M^(2^20)) := by
  induction fuel generalizing s i with
  | zero =>
    refine ⟨hNat,?_⟩
    intro t ht r
    have ht0 : t=0 := by omega
    rw [ht0]
    exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ fuel ih =>
    have hi : i < m := by omega
    have hm : m ≤ M := by rw [←h.2.order];exact hNat 3
    let g : MachineState shiftProgram := {s with pc:=7}
    have hGuard := row_guard_steps A tape s b m horizontal src out i h hi
    have hCols := columns_natural_bounds A tape b m horizontal src out i 0 m M g h.2 hi
      (by omega) hM hNat hEnd
    have hColsRun := columns_steps A tape b m horizontal src out i 0 m g h.2 (by omega)
    let t := columnsAfter b m horizontal src out 0 m g
    have htReady : ShiftReady t b m horizontal src out i m := by
      simpa only [Nat.zero_add] using hColsRun.2
    have htNat : ∀r,t.naturals r ≤ M := hCols.1
    have hFinish := row_finish_steps A tape t b m horizontal src out i htReady
    have hNextReady := rowAdvance_ready t b m horizontal src out i htReady
    have hNextNat := rowAdvance_naturals t m M htNat hm (by rw [htReady.row];exact hi)
    have htail := ih (i+1) (rowAdvance t) hNextReady (by omega) hNextNat
    constructor
    · exact htail.1
    · have hToT : runFrom shiftProgram A tape s (1+19*m)=t := by
        rw [runFrom_add,hGuard,hColsRun.1]
      have hHead := prefix_naturals_append A tape s g 1 (19*m) (M^(2^20)) hGuard
        (shift_small_prefix A tape s M 1 hM hNat (by decide)) hCols.2
      have hRowPrefix := prefix_naturals_append A tape s t (1+19*m) 3 (M^(2^20)) hToT
        hHead (shift_small_prefix A tape t M 3 hM htNat (by decide))
      have hRowRun : runFrom shiftProgram A tape s (19*m+4)=rowAdvance t := by
        rw [show 19*m+4=(1+19*m)+3 by omega,runFrom_add,hToT,hFinish]
      have hAll := prefix_naturals_append A tape s (rowAdvance t) (19*m+4)
        ((19*m+4)*fuel) (M^(2^20)) hRowRun
        (by simpa only [show 1+19*m+3=19*m+4 by omega] using hRowPrefix) htail.2
      simpa only [show (19*m+4)*(fuel+1)=(19*m+4)+(19*m+4)*fuel by ring] using hAll

theorem shift_entry_natural_bounds {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap→Bool) (s : MachineState shiftProgram) (b m : ℕ)
    (horizontal : Bool) (src out M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=m) (hh : s.naturals 4=if horizontal then 1 else 0)
    (hsrc : s.naturals 5=src) (hout : s.naturals 6=out)
    (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M) (hEnd : out+2*m*m ≤ M) :
    (∀r,(runFrom shiftProgram A tape s (19*m*m+4*m+7)).naturals r ≤ M) ∧
      (∀t,t ≤ 19*m*m+4*m+7 → ∀r,(runFrom shiftProgram A tape s t).naturals r ≤ M^(2^20)) := by
  let L := (19*m+4)*m
  let u := initialized s b
  let t := rowsAfter b m horizontal src out m u
  have hInit := initialize_steps A tape s b hpc hs hp
  have hUNat := initialized_naturals s b M hM hNat
  have hReady := initialized_ready s b m horizontal src out hs hp hm hh hsrc hout
  have hRows := rows_natural_bounds A tape b m horizontal src out 0 m M u hReady (by omega)
    hM hUNat hEnd
  have hRunRows := rows_steps A tape b m horizontal src out 0 m u hReady (by omega)
  have hToT : runFrom shiftProgram A tape s (6+L)=t := by rw [runFrom_add,hInit,hRunRows.1]
  constructor
  · rw [shift_entry_return A tape s b m horizontal src out hpc hs hp hm hh hsrc hout]
    exact hRows.1
  · have hHead := prefix_naturals_append A tape s u 6 L (M^(2^20)) hInit
      (shift_small_prefix A tape s M 6 hM hNat (by decide)) hRows.2
    have hAll := prefix_naturals_append A tape s t (6+L) 1 (M^(2^20)) hToT hHead
      (shift_small_prefix A tape t M 1 hM hRows.1 (by decide))
    simpa only [show 6+L+1=19*m*m+4*m+7 by dsimp [L];ring] using hAll

theorem shift_all_naturals_bound {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap→Bool) (s : MachineState shiftProgram) (steps M : ℕ)
    (hpc : (runFrom shiftProgram A tape s steps).pc=34)
    (hprefix : ∀t,t ≤ steps → ∀r,(runFrom shiftProgram A tape s t).naturals r ≤ M) :
    ∀t,∀r,(runFrom shiftProgram A tape s t).naturals r ≤ M :=
  runFrom_bound_of_active_return A tape s steps M 34 0 rfl hpc hprefix

#print axioms rows_natural_bounds
#print axioms shift_entry_natural_bounds
#print axioms shift_all_naturals_bound
end SchurFormal.InitialShiftVM
