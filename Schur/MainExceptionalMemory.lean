module
public import Schur.MainFormationMemory
public import Schur.MainGridRootRun
public section
namespace SchurFormal.MainVM
open Operational ExplicitSchedule ControlGrowth MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

@[expose] noncomputable def I0Memory (n b:ℕ) (memory:ℕ→BinaryFloat):Prop:=
  ∀a,a<4*n*n → memory a=initialOutputMemory (fun _=>floatZero) 0 n (roundBits b 0) (roundBits b 1) a

theorem output_matrix_of_memory_eq (n base:ℕ) (side:Fin 2) (initial current:ℕ→BinaryFloat)
    (frame:∀a,base≤a → a<base+4*n*n → current a=initial a):
    outputMatrix current base n side=outputMatrix initial base n side:=by
  funext i j
  have hf:=flatIndex_lt i.isLt j.isLt
  have hs:=side.isLt
  have hr:base≤address base 2 (n*i.val+j.val) side.val ∧
      address base 2 (n*i.val+j.val) side.val+1<base+4*n*n:=by
    have count:4*n*n=4*(n*n):=by ring
    rw [count]
    dsimp only [address]
    omega
  unfold outputMatrix memoryComplex
  rw [frame _ hr.1 (by omega),frame _ (by omega) hr.2]

theorem main_formed_i0_memory (s t:MachineState mainProgram) (n kd kp:ℕ)
    (ready:MainReadyToForm s n kd kp) (formed:MainFormedReturn s t n kd kp):
    I0Memory n (requestedPrecision n kd kp) t.memory:=by
  intro a ha
  have hmem:=main_formed_memory_region s t n kd kp formed .exceptional
    (by decide) (by decide) (by decide) (by decide) a
    (by simpa only [BFSHeap.Contains,BFSHeap.exceptional_base,BFSHeap.exceptional_length,
      Nat.zero_add,Nat.zero_le,true_and] using ha)
  rw [hmem,ready.memory]

theorem i0_memory_of_root_frame (n b:ℕ) (initial current:ℕ→BinaryFloat)
    (hi:I0Memory n b initial)
    (frame:∀a,(a<BFSHeap.base n .basis ∨ BFSHeap.base n .basis+2*n*n≤a) →
      a≠BFSHeap.base n .markers → a≠BFSHeap.base n .markers+n →
      (a<BFSHeap.base n .cells ∨ BFSHeap.base n .cells+4≤a) → current a=initial a):
    I0Memory n b current:=by
  have hb:=BFSHeap.region_separated n .exceptional .basis (by decide)
  have hm:=BFSHeap.region_separated n .exceptional .markers (by decide)
  have hc:=BFSHeap.region_separated n .exceptional .cells (by decide)
  simp only [BFSHeap.exceptional_base,BFSHeap.exceptional_length,Nat.zero_add] at hb hm hc
  intro a ha
  exact (frame a (Or.inl (ha.trans_le hb)) (by omega) (by omega)
    (Or.inl (ha.trans_le hc))).trans (hi a ha)

theorem represented_pair_of_i0 {n:ℕ} (s:MachineState mainProgram) (b:ℕ)
    (hb:2≤b) (halt:s.status=.halted 0) (hmem:I0Memory n b s.memory):
    representedOutput (n:=n) s=(1,0):=by
  have hz:realValue (roundBits b 0)=0:=by simp [roundBits,realValue,floatZero]
  have ho:realValue (roundBits b 1)=1:=by simpa using roundBits_exact_powerTwo b hb 0
  have matrices:=initialOutputMemory_matrices (n:=n) (fun _=>floatZero) 0 (roundBits b 0) (roundBits b 1) hz ho
  rw [representedOutput_eq_outputMatrix s 0 halt]
  apply Prod.ext
  · exact (output_matrix_of_memory_eq n 0 0 _ s.memory
      (fun a _ ha=>hmem a (by omega))).trans matrices.1
  · exact (output_matrix_of_memory_eq n 0 1 _ s.memory
      (fun a _ ha=>hmem a (by omega))).trans matrices.2

end SchurFormal.MainVM
