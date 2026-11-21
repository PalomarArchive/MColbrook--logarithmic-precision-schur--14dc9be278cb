module
public import Schur.MaskProgram
public import Schur.PartitionMarkers
public section
namespace SchurFormal.MaskVM
open SchurFormal.Operational SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem columnsAfter_memory_outside (s : MachineState maskProgram) (n base i j leader k addr : ℕ)
    (hi : i < n) (hj : j+k ≤ n)
    (haddr : addr < base ∨ base+2*n*n ≤ addr) :
    (columnsAfter s n base i j leader k).memory addr=s.memory addr := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    rw [columnsAfter,ih _ (j+1) (by omega)]
    obtain ⟨hlo,hhi⟩ := MultiplyVM.address_bounds (base:=base) hi (show j < n by omega)
    apply columnAfter_memory_outside <;> omega

theorem rowAfter_memory_outside (s : MachineState maskProgram) (n base marker i leader addr : ℕ)
    (hi : i < n) (haddr : addr < base ∨ base+2*n*n ≤ addr) :
    (rowAfter s n base marker i leader).memory addr=s.memory addr := by
  exact columnsAfter_memory_outside (rowStartAfter s marker i) n base i 0
    (nextLeader s.memory marker i leader) n addr hi (by omega) haddr

theorem rowsAfter_memory_outside (s : MachineState maskProgram) (n base marker i leader k addr : ℕ)
    (hi : i+k ≤ n) (haddr : addr < base ∨ base+2*n*n ≤ addr) :
    (rowsAfter s n base marker i leader k).memory addr=s.memory addr := by
  induction k generalizing s i leader with
  | zero => rfl
  | succ k ih =>
    rw [rowsAfter,ih _ (i+1) (nextLeader s.memory marker i leader) (by omega)]
    exact rowAfter_memory_outside s n base marker i leader addr (by omega) haddr

theorem rowAfter_markers (s : MachineState maskProgram) (n base marker i leader : ℕ)
    (hi : i < n) (hsep : marker+n ≤ base ∨ base+2*n*n ≤ marker) :
    ∀ j,j < n → (rowAfter s n base marker i leader).memory (marker+j)=s.memory (marker+j) := by
  intro j hj
  apply rowAfter_memory_outside s n base marker i leader (marker+j) hi
  omega

theorem rowAfter_entries (s : MachineState maskProgram) (n base marker i leader u v : ℕ)
    (hv : v < n) :
    MultiplyVM.memoryComplex (rowAfter s n base marker i leader).memory base n u v=
      if u=i ∧ v < nextLeader s.memory marker i leader then 0
      else MultiplyVM.memoryComplex s.memory base n u v := by
  have h := columnsAfter_entries (rowStartAfter s marker i) n base i 0
    (nextLeader s.memory marker i leader) n u v (by omega) hv
  simpa only [rowAfter,rowExitAfter,rowStartAfter,Nat.zero_le,Nat.zero_add,hv,true_and] using h

theorem nextLeader_eq_scan (s : MachineState maskProgram) (n marker i : ℕ)
    (markers : ℕ→Bool) (hi : i < n)
    (hmarkers : ∀ j,j < n → (realValue (s.memory (marker+j))=0 ↔ markers j=false)) :
    nextLeader s.memory marker i (scanLeader markers i)=scanLeader markers (i+1) := by
  cases hm : markers i with
  | false =>
    have hz := (hmarkers i hi).mpr hm
    simp only [nextLeader,hz,ite_true,scanLeader,hm,Bool.false_eq_true,ite_false]
  | true =>
    have hnz : realValue (s.memory (marker+i))≠0 := by
      intro hz
      have hh := (hmarkers i hi).mp hz
      rw [hm] at hh
      cases hh
    simp only [nextLeader,ite_eq_right hnz,scanLeader,hm,ite_true]

theorem rowsAfter_entries (s : MachineState maskProgram) (n base marker i k u v : ℕ)
    (markers : ℕ→Bool) (hi : i+k ≤ n) (hv : v < n)
    (hsep : marker+n ≤ base ∨ base+2*n*n ≤ marker)
    (hmarkers : ∀ j,j < n → (realValue (s.memory (marker+j))=0 ↔ markers j=false)) :
    MultiplyVM.memoryComplex
      (rowsAfter s n base marker i (scanLeader markers i) k).memory base n u v=
      if i ≤ u ∧ u < i+k ∧ v < scanLeader markers (u+1) then 0
      else MultiplyVM.memoryComplex s.memory base n u v := by
  induction k generalizing s i with
  | zero => rw [rowsAfter,ite_eq_right (by omega)]
  | succ k ih =>
    have hi0 : i < n := by omega
    have hKeep := rowAfter_markers s n base marker i (scanLeader markers i) hi0 hsep
    have hMarkers' : ∀ j,j < n →
        (realValue ((rowAfter s n base marker i (scanLeader markers i)).memory (marker+j))=0 ↔
          markers j=false) := by
      intro j hj
      rw [hKeep j hj]
      exact hmarkers j hj
    have hLeader := nextLeader_eq_scan s n marker i markers hi0 hmarkers
    rw [rowsAfter,hLeader,ih _ (i+1) (by omega) hMarkers']
    by_cases ht : i+1 ≤ u ∧ u < i+1+k ∧ v < scanLeader markers (u+1)
    · rw [ite_eq_left ht,ite_eq_left (by omega)]
    · rw [ite_eq_right ht,rowAfter_entries _ n base marker i (scanLeader markers i) u v hv,hLeader]
      have he : (u=i ∧ v < scanLeader markers (i+1)) ↔
          (i ≤ u ∧ u < i+(k+1) ∧ v < scanLeader markers (u+1)) := by
        constructor
        · rintro ⟨rfl,hv⟩
          exact ⟨le_rfl,by omega,hv⟩
        · intro hw
          have hu : u=i := by
            by_contra hne
            apply ht
            exact ⟨by omega,by omega,hw.2.2⟩
          subst u
          exact ⟨rfl,hw.2.2⟩
      simp only [he]

theorem maskAfter_value (s : MachineState maskProgram) (n base marker : ℕ)
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=n)
    (hsep : marker+n ≤ base ∨ base+2*n*n ≤ marker)
    (hmarkers : ∀ j,j < n →
      (realValue (s.memory (marker+j))=0 ↔ boundaryMarker nodes j=false)) :
    ∀ i j : Fin n,
      MultiplyVM.memoryComplex (maskAfter s n base marker).memory base n i.val j.val=
        maskedValue nodes (fun a b : Fin n => MultiplyVM.memoryComplex s.memory base n a.val b.val) i j := by
  intro i j
  have h := rowsAfter_entries (setupAfter s) n base marker 0 n i.val j.val (boundaryMarker nodes)
    (by omega) j.isLt hsep hmarkers
  obtain ⟨leader,hl⟩ := rowBlockStart_exists nodes 0 i.val (Nat.zero_le _) (by simpa only [Nat.zero_add,hsum] using i.isLt)
  have hscan := scanLeader_rowBlockStart nodes i.val leader hl
  have hzero : scanLeader (boundaryMarker nodes) 0=0 := rfl
  simpa only [maskAfter,returnAfter,setupAfter,Nat.zero_le,Nat.zero_add,i.isLt,
    true_and,maskedValue,hl,hscan,hzero] using h

theorem mask_program_value {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState maskProgram) (b n base marker : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hb : s.precision=some b)
    (hn : s.naturals 0=n) (hbase : s.naturals 3=base) (hmarker : s.naturals 4=marker)
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=n)
    (hsep : marker+n ≤ base ∨ base+2*n*n ≤ marker)
    (hmarkers : ∀ j,j < n →
      (realValue (s.memory (marker+j))=0 ↔ boundaryMarker nodes j=false)) :
    ∀ i j : Fin n,
      MultiplyVM.memoryComplex
        (runFrom maskProgram A tape s ((10*n+8)*n+7)).memory base n i.val j.val=
        maskedValue nodes (fun a b : Fin n => MultiplyVM.memoryComplex s.memory base n a.val b.val) i j := by
  rw [mask_steps A tape s b n base marker hpc hs hb hn hbase hmarker]
  exact maskAfter_value s n base marker nodes hsum hsep hmarkers

end SchurFormal.MaskVM
