module
public import Schur.AdjointProgram
public import Schur.AdjointIndices
public import Schur.StoredSign
public section
namespace SchurFormal.AdjointVM
open Operational MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

@[expose] noncomputable def outputComponent (b source k : ℕ)
    (memory : ℕ → BinaryFloat) (e : Fin 2) : BinaryFloat :=
  if e.val=0 then memory (sourceAddress source k)
  else roundBits b (-realValue (memory (sourceAddress source k+1)))

theorem entry_memory_outside (s : MachineState adjointProgram)
    (b m source target k address : ℕ)
    (h0:address≠targetAddress m target k)
    (h1:address≠targetAddress m target k+1) :
    (entryAfter s b m source target k).memory address=s.memory address := by
  simp [entryAfter,Function.update_apply,h0,h1]

theorem entry_target_component (s : MachineState adjointProgram)
    (b m source target k : ℕ) (e : Fin 2) :
    (entryAfter s b m source target k).memory (targetAddress m target k+e.val)=
      outputComponent b source k s.memory e := by
  fin_cases e <;> simp [entryAfter,outputComponent,Function.update_apply]

theorem entry_source_component (s : MachineState adjointProgram)
    (b m source target k j : ℕ) (e : Fin 2) (hj:j<m*m)
    (hsep:source+2*(m*m)≤target) :
    (entryAfter s b m source target k).memory (sourceAddress source j+e.val)=
      s.memory (sourceAddress source j+e.val) := by
  have hlo:target≤targetAddress m target k:=by simp [targetAddress]
  apply entry_memory_outside <;> dsimp [sourceAddress] <;> omega

theorem entry_other_target_component (s : MachineState adjointProgram)
    (b m source target k j : ℕ) (e : Fin 2)
    (hk:k<m*m) (hj:j<m*m) (hne:j≠k) :
    (entryAfter s b m source target k).memory (targetAddress m target j+e.val)=
      s.memory (targetAddress m target j+e.val) := by
  have hneq (f : Fin 2)
      (he:targetAddress m target j+e.val=targetAddress m target k+f.val) : False:=by
    have he':target+2*transposeIndex m j+e.val=target+2*transposeIndex m k+f.val:=he
    exact hne (transpose_component_injective hj hk e.isLt f.isLt he').1
  apply entry_memory_outside
  · intro he;exact hneq 0 (by simpa using he)
  · intro he;exact hneq 1 he

structure MemoryReady (s : MachineState adjointProgram)
    (b m source target k : ℕ) (memory : ℕ → BinaryFloat) : Prop where
  input:∀j,j<m*m → ∀e:Fin 2,
    s.memory (sourceAddress source j+e.val)=memory (sourceAddress source j+e.val)
  filled:∀j,j<k → ∀e:Fin 2,
    s.memory (targetAddress m target j+e.val)=outputComponent b source j memory e
  outside:∀address,address<target∨target+2*(m*m)≤address →
    s.memory address=memory address

theorem outputComponent_eq_original (s : MachineState adjointProgram)
    (b m source target k j : ℕ) (memory : ℕ → BinaryFloat)
    (h:MemoryReady s b m source target k memory) (hj:j<m*m) (e : Fin 2) :
    outputComponent b source j s.memory e=outputComponent b source j memory e := by
  have h0:=h.input j hj 0
  have h1:=h.input j hj 1
  fin_cases e
  · simpa [outputComponent] using h0
  · simpa [outputComponent] using congrArg (fun x=>roundBits b (-realValue x)) h1

theorem memory_step (s : MachineState adjointProgram)
    (b m source target k : ℕ) (memory : ℕ → BinaryFloat)
    (h:MemoryReady s b m source target k memory) (hk:k<m*m)
    (hsep:source+2*(m*m)≤target) :
    MemoryReady (entryAfter s b m source target k) b m source target (k+1) memory := by
  constructor
  · intro j hj e
    rw [entry_source_component s b m source target k j e hj hsep]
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

theorem initialized_memory (s : MachineState adjointProgram)
    (b m source target : ℕ) :
    MemoryReady (initialized s b m) b m source target 0 s.memory := by
  constructor
  · intro j hj e;rfl
  · intro j hj e;omega
  · intro address ha;rfl

theorem loop_memory (s : MachineState adjointProgram)
    (b m source target k l : ℕ) (memory : ℕ → BinaryFloat)
    (h:MemoryReady s b m source target k memory) (hl:k+l≤m*m)
    (hsep:source+2*(m*m)≤target) :
    MemoryReady (loopAfter b m source target s k l) b m source target (k+l) memory := by
  induction l generalizing s k with
  | zero=>simpa only [loopAfter,Nat.add_zero] using h
  | succ l ih=>
    have hh:=ih (entryAfter s b m source target k) (k+1)
      (memory_step s b m source target k memory h (by omega) hsep) (by omega)
    simpa only [loopAfter,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem adjoint_memory (s : MachineState adjointProgram) (b m source target : ℕ)
    (hsep:source+2*(m*m)≤target) :
    MemoryReady (adjointAfter s b m source target) b m source target (m*m) s.memory := by
  have h:=loop_memory (initialized s b m) b m source target 0 (m*m) s.memory
    (initialized_memory s b m source target) (by omega) hsep
  refine ⟨?_,?_,?_⟩
  · exact h.input
  · simpa only [Nat.zero_add,adjointAfter] using h.filled
  · exact h.outside

theorem adjoint_matrix (s : MachineState adjointProgram) (b m source target : ℕ)
    (hb:2≤b) (hsep:source+2*(m*m)≤target)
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
  have h:=adjoint_memory s b m source target hsep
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

end SchurFormal.AdjointVM
