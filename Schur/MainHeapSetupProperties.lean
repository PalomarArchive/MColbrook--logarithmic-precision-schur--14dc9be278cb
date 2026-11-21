module
public import Schur.MainHeapSetupKernel
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem heap_setup_context (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (heapSetup s n) n kd kp:=by
  constructor
  · exact h.status
  · exact h.precision
  · intro i
    have hi:=i.isLt
    have h5:16+i.val≠5:=by omega
    have h7:16+i.val≠7:=by omega
    have h512:16+i.val≠512:=by omega
    have h513:16+i.val≠513:=by omega
    have h514:16+i.val≠514:=by omega
    have h515:16+i.val≠515:=by omega
    have h516:16+i.val≠516:=by omega
    have h517:16+i.val≠517:=by omega
    have h518:16+i.val≠518:=by omega
    have h519:16+i.val≠519:=by omega
    have h520:16+i.val≠520:=by omega
    have h521:16+i.val≠521:=by omega
    have h522:16+i.val≠522:=by omega
    have h523:16+i.val≠523:=by omega
    have h524:16+i.val≠524:=by omega
    have h525:16+i.val≠525:=by omega
    have h526:16+i.val≠526:=by omega
    have h527:16+i.val≠527:=by omega
    have h528:16+i.val≠528:=by omega
    have h700:16+i.val≠700:=by omega
    have hn32:(cacheN ⟨16+i.val,by omega⟩).val≠(mainN 32).val:=by
      change familyNaturalCount mainSources+512+(16+i.val)≠32
      omega
    have hn33:(cacheN ⟨16+i.val,by omega⟩).val≠(mainN 33).val:=by
      change familyNaturalCount mainSources+512+(16+i.val)≠33
      omega
    have hn34:(cacheN ⟨16+i.val,by omega⟩).val≠(mainN 34).val:=by
      change familyNaturalCount mainSources+512+(16+i.val)≠34
      omega
    have hn35:(cacheN ⟨16+i.val,by omega⟩).val≠(mainN 35).val:=by
      change familyNaturalCount mainSources+512+(16+i.val)≠35
      omega
    have hn36:(cacheN ⟨16+i.val,by omega⟩).val≠(mainN 36).val:=by
      change familyNaturalCount mainSources+512+(16+i.val)≠36
      omega
    simpa [heapSetup,cacheTable,heapBaseRegister,Function.update_apply,
      cacheN_injective.eq_iff,Fin.ext_iff,cacheN_ne_mainN,h5,h7,h512,h513,h514,h515,h516,h517,h518,h519,h520,h521,h522,h523,h524,h525,h526,h527,h528,h700,hn32,hn33,hn34,hn35,hn36] using h.values i
  all_goals simpa [heapSetup,heapBaseRegister,Function.update_apply,cacheN_injective.eq_iff,
    cacheN_ne_mainN] using (by first | exact h.zero | exact h.one | exact h.two | exact h.four | exact h.eight)

theorem heap_setup_basis_layout (s:MachineState mainProgram) (n:ℕ):
    (∀j:Fin 17,(heapSetup s n).naturals (heapBaseRegister j)=j.val*BFSHeap.stride n) ∧
      (heapSetup s n).naturals (cacheN 700)=n^3 ∧
      (heapSetup s n).naturals (mainN 32)=n ∧
      (heapSetup s n).naturals (mainN 33)=0 ∧
      (heapSetup s n).naturals (mainN 34)=0 ∧
      (heapSetup s n).naturals (mainN 35)=0 ∧
      (heapSetup s n).naturals (mainN 36)=0:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [heapSetup,heapBaseRegister,Function.update_apply,cacheN_injective.eq_iff,
      cacheN_ne_mainN,BFSHeap.stride,pow_two,mul_comm,mul_left_comm,mul_assoc]
  all_goals simp [heapSetup,heapBaseRegister,Function.update_apply,cacheN_injective.eq_iff,
    mainN_injective.eq_iff,mainN_ne_cacheN,cacheN_ne_mainN,pow_succ,mul_one]

theorem heap_setup_real_cache (s:MachineState mainProgram) (n:ℕ):
    (heapSetup s n).reals (cacheR 4)=s.reals (mainR 13) ∧
      (heapSetup s n).reals (cacheR 5)=s.reals (mainR 22) ∧
      ∀j:Fin 128,j≠4 → j≠5 → (heapSetup s n).reals (cacheR j)=s.reals (cacheR j):=by
  simp only [heapSetup,Function.update_apply,cacheR_injective.eq_iff]
  norm_num
  intro j h4 h5
  simp [h4,h5]

theorem heap_setup_naturals (s:MachineState mainProgram) (n M:ℕ)
    (hM:2^20≤M) (hNat:∀r,s.naturals r≤M)
    (hregion:16*BFSHeap.stride n≤M) (hcap:n^3≤M):
    ∀r,(heapSetup s n).naturals r≤M:=by
  have hstride:0<BFSHeap.stride n:=BFSHeap.stride_pos n
  have hn:n≤BFSHeap.stride n:=by
    have hh:=BFSHeap.length_le_stride n .scratch
    have hp:n≤(n+1)^2:=by nlinarith
    dsimp [BFSHeap.stride]
    nlinarith
  have hs:(n+1)*(n+1)*2^20=BFSHeap.stride n:=by simp [BFSHeap.stride,pow_two,mul_comm]
  have hc:n*n*n=n^3:=by ring
  have upd (f:Fin (mainProgram.extraNaturals+3)→ℕ) (reg:Fin (mainProgram.extraNaturals+3)) (value:ℕ)
      (hf:∀r,f r≤M) (hv:value≤M):∀r,Function.update f reg value r≤M:=by
    intro r
    by_cases hh:r=reg
    · simpa [hh] using hv
    · simpa [hh] using hf r
  change ∀r,(heapSetup s n).naturals r≤M
  dsimp only [heapSetup]
  repeat' apply upd
  all_goals first | exact hNat | (rw [hs];omega) | (rw [hc];exact hcap) | omega

end SchurFormal.MainVM
