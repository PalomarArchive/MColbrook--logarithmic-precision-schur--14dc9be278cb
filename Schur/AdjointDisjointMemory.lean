module
public import Schur.AdjointRefinement
public section
namespace SchurFormal.AdjointVM
open Operational MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem entry_source_component_disjoint (s : MachineState adjointProgram)
    (b m source target k j : ℕ) (e : Fin 2) (hk:k<m*m) (hj:j<m*m)
    (hsep:source+2*(m*m)≤target ∨ target+2*(m*m)≤source) :
    (entryAfter s b m source target k).memory (sourceAddress source j+e.val)=
      s.memory (sourceAddress source j+e.val) := by
  rcases hsep with left|right
  · exact entry_source_component s b m source target k j e hj left
  · have ht:=transposeIndex_lt hk
    dsimp [transposeIndex] at ht
    have he:=e.isLt
    apply entry_memory_outside <;> dsimp [sourceAddress,targetAddress] <;> omega

theorem memory_step_disjoint (s : MachineState adjointProgram)
    (b m source target k : ℕ) (memory : ℕ → BinaryFloat)
    (h:MemoryReady s b m source target k memory) (hk:k<m*m)
    (hsep:source+2*(m*m)≤target ∨ target+2*(m*m)≤source) :
    MemoryReady (entryAfter s b m source target k) b m source target (k+1) memory := by
  constructor
  · intro j hj e
    rw [entry_source_component_disjoint s b m source target k j e hk hj hsep]
    exact h.input j hj e
  · intro j hj e
    by_cases he:j=k
    · subst j
      rw [entry_target_component]
      exact outputComponent_eq_original s b m source target k k memory h hk e
    · rw [entry_other_target_component s b m source target k j e hk (by omega) he]
      exact h.filled j (by omega) e
  · intro address ha
    have ht:=transposeIndex_lt hk
    have h0:address≠targetAddress m target k:=by
      dsimp [targetAddress,transposeIndex] at *;omega
    have h1:address≠targetAddress m target k+1:=by
      dsimp [targetAddress,transposeIndex] at *;omega
    rw [entry_memory_outside s b m source target k address h0 h1]
    exact h.outside address ha

theorem loop_memory_disjoint (s : MachineState adjointProgram)
    (b m source target k l : ℕ) (memory : ℕ → BinaryFloat)
    (h:MemoryReady s b m source target k memory) (hl:k+l≤m*m)
    (hsep:source+2*(m*m)≤target ∨ target+2*(m*m)≤source) :
    MemoryReady (loopAfter b m source target s k l) b m source target (k+l) memory := by
  induction l generalizing s k with
  | zero=>simpa only [loopAfter,Nat.add_zero] using h
  | succ l ih=>
    have hh:=ih (entryAfter s b m source target k) (k+1)
      (memory_step_disjoint s b m source target k memory h (by omega) hsep) (by omega)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem adjoint_memory_disjoint (s : MachineState adjointProgram) (b m source target : ℕ)
    (hsep:source+2*(m*m)≤target ∨ target+2*(m*m)≤source) :
    MemoryReady (adjointAfter s b m source target) b m source target (m*m) s.memory := by
  have h:=loop_memory_disjoint (initialized s b m) b m source target 0 (m*m) s.memory
    (initialized_memory s b m source target) (by omega) hsep
  refine ⟨?_,?_,?_⟩
  · exact h.input
  · simpa only [Nat.zero_add,adjointAfter] using h.filled
  · exact h.outside

theorem adjoint_matrix_disjoint (s : MachineState adjointProgram) (b m source target : ℕ)
    (hb:2≤b) (hsep:source+2*(m*m)≤target ∨ target+2*(m*m)≤source)
    (hfit:∀i j:Fin m,fitsPrecision b (s.memory (address source m i.val j.val+1))) :
    ∀i j:Fin m,
      memoryComplex (adjointAfter s b m source target).memory target m i.val j.val=
        star (memoryComplex s.memory source m j.val i.val) := by
  intro i j
  let k:=m*j.val+i.val
  have hk:k<m*m:=flatIndex_lt j.isLt i.isLt
  have ht:targetAddress m target k=address target m i.val j.val:=by
    change target+2*transposeIndex m (m*j.val+i.val)=_
    rw [transposeIndex_pair j.isLt i.isLt]
    simp [address,Nat.mul_comm,Nat.add_comm]
  have hs:sourceAddress source k=address source m j.val i.val:=by
    simp [sourceAddress,k,address,Nat.mul_comm,Nat.add_comm]
  have h:=adjoint_memory_disjoint s b m source target hsep
  have hre:=h.filled k hk 0
  have him:=h.filled k hk 1
  simp only [Fin.val_zero,Nat.add_zero] at hre
  simp only [Fin.val_one] at him
  rw [ht] at hre him
  apply Complex.ext
  · simpa [memoryComplex,outputComponent,hs] using congrArg realValue hre
  · have hv:=congrArg realValue him
    simpa [memoryComplex,outputComponent,hs,
      roundBits_neg_stored b hb _ (hfit j i)] using hv

theorem adjoint_entry_matrix_disjoint {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b source target : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target)
    (hb:2≤b) (hsep:source+2*(m*m)≤target ∨ target+2*(m*m)≤source)
    (hfit:∀i j:Fin m,fitsPrecision b (s.memory (address source m i.val j.val+1))) :
    let final:=runFrom adjointProgram A tape s (17*(m*m)+6)
    final.pc=40 ∧ final.status=.running ∧ final.precision=some b ∧ final.usedBits=s.usedBits ∧
    (∀i j:Fin m,memoryComplex final.memory target m i.val j.val=
      star (memoryComplex s.memory source m j.val i.val)) ∧
    ∀a,a<target∨target+2*(m*m)≤a → final.memory a=s.memory a := by
  dsimp only
  rw [adjoint_entry_return A tape s b m source target hpc hs hp hm hsrc hout]
  have frame:=adjoint_frame s b m source target
  have memory:=adjoint_memory_disjoint s b m source target hsep
  exact ⟨frame.1,frame.2.2.2.trans hs,frame.2.1.trans hp,frame.2.2.1,
    adjoint_matrix_disjoint s b m source target hb hsep hfit,memory.outside⟩

#print axioms entry_source_component_disjoint
#print axioms memory_step_disjoint
#print axioms loop_memory_disjoint
#print axioms adjoint_memory_disjoint
#print axioms adjoint_matrix_disjoint
#print axioms adjoint_entry_matrix_disjoint
end SchurFormal.AdjointVM
