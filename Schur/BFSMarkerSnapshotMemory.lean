module
public import Schur.BFSInitializationControls
public import Schur.CopyOutside
public section
namespace SchurFormal.BFSInitializationVM
open SchurFormal.Operational CopyVM
set_option backward.isDefEq.respectTransparency false

theorem snapshot_copy_memory (s : MachineState copyProgram) (n source target addr : ℕ)
    (hsep : Separated (snapshotConfig n source target)) :
    (copyAfter s (snapshotConfig n source target)).memory addr=
      if target ≤ addr ∧ addr < target+2*(n+1) then s.memory (source+(addr-target))
      else s.memory addr := by
  by_cases hin : target ≤ addr ∧ addr < target+2*(n+1)
  · rw [ite_eq_left hin]
    let offset := addr-target
    let row := offset/2
    let e : Fin 2 := ⟨offset%2,Nat.mod_lt _ (by decide)⟩
    have hrow : row < (snapshotConfig n source target).rows := by
      change row<n+1
      dsimp [row,offset]
      omega
    have hcols : (snapshotConfig n source target).targetCol+(snapshotConfig n source target).cols ≤
        (snapshotConfig n source target).targetStride := by change 0+1 ≤ 1; omega
    have hmem := copyAfter_target_component s _ hsep hcols row 0 hrow (by change 0<1; decide) e
    have ht : targetAddress (snapshotConfig n source target) row 0+e.val=addr := by
      simp only [targetAddress,snapshotConfig,MultiplyVM.address,Nat.zero_add,Nat.add_zero,Nat.mul_one]
      dsimp [row,e,offset]
      omega
    have hs : sourceAddress (snapshotConfig n source target) row 0+e.val=source+(addr-target) := by
      simp only [sourceAddress,snapshotConfig,MultiplyVM.address,Nat.zero_add,Nat.add_zero,Nat.mul_one]
      dsimp [row,e,offset]
      omega
    rw [ht,hs] at hmem
    exact hmem
  · rw [ite_eq_right hin]
    apply copyAfter_memory_outside_all
    intro u hu v hv e heq
    change u<n+1 at hu
    change v<1 at hv
    have hv0 : v=0 := by omega
    subst v
    have he := e.isLt
    simp only [targetAddress,snapshotConfig,MultiplyVM.address,Nat.zero_add,Nat.add_zero,Nat.mul_one] at heq
    apply hin
    constructor <;> omega

theorem snapshot_copy_markers (s : MachineState copyProgram) (n source target : ℕ)
    (hsep : Separated (snapshotConfig n source target)) :
    ∀j,j ≤ n →
      (copyAfter s (snapshotConfig n source target)).memory (target+j)=s.memory (source+j) := by
  intro j hj
  rw [snapshot_copy_memory s n source target (target+j) hsep,ite_eq_left (by constructor <;> omega)]
  congr 1
  omega
end SchurFormal.BFSInitializationVM
