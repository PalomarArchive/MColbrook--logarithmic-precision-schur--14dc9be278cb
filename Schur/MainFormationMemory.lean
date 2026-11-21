module
public import Schur.MainFormationRunTotal
public section
namespace SchurFormal.MainVM
open Operational ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem main_formed_memory_region (s t:MachineState mainProgram) (n kd kp:ℕ)
    (formed:MainFormedReturn s t n kd kp) (region:BFSHeap.Region)
    (hi:region≠.input) (hg:region≠.compact) (hr:region≠.raw) (hs:region≠.schur)
    (a:ℕ) (ha:BFSHeap.Contains n region a):t.memory a=s.memory a:=by
  have outside (other:BFSHeap.Region) (ho:region≠other):
      a<BFSHeap.base n other ∨ BFSHeap.base n other+BFSHeap.length n other≤a:=by
    have hd:=BFSHeap.regions_disjoint n region other ho a ha
    unfold BFSHeap.Contains at hd
    omega
  exact formed.memory a (outside .input hi) (outside .compact hg)
    (outside .raw hr) (outside .schur hs)

theorem main_ready_memory_zero_region (s:MachineState mainProgram) (n kd kp:ℕ)
    (ready:MainReadyToForm s n kd kp) (region:BFSHeap.Region) (hr:region≠.exceptional)
    (a:ℕ) (ha:BFSHeap.Contains n region a):s.memory a=floatZero:=by
  have outside:=BFSHeap.regions_disjoint n region .exceptional hr a ha
  have hfar:4*n*n≤a:=by
    simp only [BFSHeap.Contains,BFSHeap.exceptional_base,BFSHeap.exceptional_length,Nat.zero_add] at outside
    omega
  have hdiag:¬∃k,k<n ∧ a=4*(n+1)*k:=by
    rintro ⟨k,hk,rfl⟩
    have hmul:=Nat.mul_le_mul_left (n+1) (show k+1≤n by omega)
    nlinarith
  have hnot:¬(0≤a ∧ a<4*n*n):=by omega
  rw [ready.memory]
  simp only [initialOutputMemory,Nat.zero_add,hdiag,hnot,ite_false]

theorem main_formed_memory_zero_region (s t:MachineState mainProgram) (n kd kp:ℕ)
    (ready:MainReadyToForm s n kd kp) (formed:MainFormedReturn s t n kd kp)
    (region:BFSHeap.Region) (he:region≠.exceptional)
    (hi:region≠.input) (hg:region≠.compact) (hr:region≠.raw) (hs:region≠.schur)
    (a:ℕ) (ha:BFSHeap.Contains n region a):t.memory a=floatZero:=by
  rw [main_formed_memory_region s t n kd kp formed region hi hg hr hs a ha]
  exact main_ready_memory_zero_region s n kd kp ready region he a ha

theorem main_formed_zero_root_inputs (s t:MachineState mainProgram) (n kd kp:ℕ)
    (ready:MainReadyToForm s n kd kp) (formed:MainFormedReturn s t n kd kp):
    (∀a,BFSHeap.base n .basis≤a → a<BFSHeap.base n .basis+2*n*n → realValue (t.memory a)=0) ∧
      ∀ i,0 < i → i < n → realValue (t.memory (BFSHeap.base n .markers+i))=0:=by
  constructor
  · intro a hlo hhi
    have hm:=main_formed_memory_zero_region s t n kd kp ready formed .basis
      (by decide) (by decide) (by decide) (by decide) (by decide) a ⟨hlo,hhi⟩
    rw [hm]
    simp only [realValue,floatZero,Int.cast_zero,zero_mul]
  · intro i _ hi
    have hmark:BFSHeap.Contains n .markers (BFSHeap.base n .markers+i):=by
      unfold BFSHeap.Contains
      change _≤_ ∧ _<BFSHeap.base n .markers+2*(n+1)
      omega
    have hm:=main_formed_memory_zero_region s t n kd kp ready formed .markers
      (by decide) (by decide) (by decide) (by decide) (by decide) _ hmark
    rw [hm]
    simp only [realValue,floatZero,Int.cast_zero,zero_mul]

end SchurFormal.MainVM
