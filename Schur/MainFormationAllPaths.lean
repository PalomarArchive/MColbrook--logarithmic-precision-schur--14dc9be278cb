module
public import Schur.MainFormationCall
public import Schur.InitialFormationAllPaths
public import Schur.InitialFormationBounds
public import Schur.MainHeapEnvelope
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

structure MainFormationTotalReturn (s t:MachineState mainProgram) (n kd kp:ℕ):Prop where
  context:MainScheduleContext t n kd kp
  pc:t.pc=mainEmbedding_6.labels 900
  bits:t.usedBits≤s.usedBits+2*(requestParameters n kd kp).mU*(n*n)
  flag:t.naturals (mainN 143)=0 ∨ t.naturals (mainN 143)=1
  entries:t.naturals (mainN 137)=0 ∨ t.naturals (mainN 137)=n*n
  cacheN:∀j,t.naturals (cacheN j)=s.naturals (cacheN j)
  cacheR:∀j,t.reals (cacheR j)=s.reals (cacheR j)
  memory:∀a,(a<BFSHeap.base n .input ∨ BFSHeap.base n .input+2*n*n≤a) →
    (a<BFSHeap.base n .compact ∨ BFSHeap.base n .compact+2*n*n≤a) →
    (a<BFSHeap.base n .raw ∨ BFSHeap.base n .raw+2*n*n≤a) →
    (a<BFSHeap.base n .schur ∨ BFSHeap.base n .schur+2*n*n≤a) →t.memory a=s.memory a

theorem main_formation_call_all_paths {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp M:ℕ) (hv:Valid n kd kp)
    (h:MainFormationInputs s n kd kp)
    (hcap:s.usedBits+2*(requestParameters n kd kp).mU*(n*n)≤cap)
    (res:SamplerMatrixVM.MatrixNaturalResources M (requestParameters n kd kp).mU (requestParameters n kd kp).J)
    (hNat:∀r,s.naturals r≤M) (hHeap:BFSHeap.capacity n+1≤M):
    ∃steps≤1024*(n+1)^2*((requestParameters n kd kp).mU+(requestParameters n kd kp).J+1),
      MainFormationTotalReturn s (runFrom mainProgram A tape s steps) n kd kp ∧
        (∀r,(runFrom mainProgram A tape s steps).naturals r≤M) ∧
        ∀t,t≤steps → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^16):=by
  let b:=requestedPrecision n kd kp
  let p:=requestParameters n kd kp
  let src:=projectState mainEmbedding_6.toRegisterEmbedding 0 s
  have numerical:=requested_vm_hypotheses n kd kp n b hv hv.1 le_rfl le_rfl
  have order:=requested_formation_order n kd kp b hv le_rfl
  have ell1:1≤p.ell:=by change 1≤(requestParameters n kd kp).ell;have:=numerical.endpoint;omega
  have series1:1≤p.J:=by change 1≤(requestParameters n kd kp).J;have:=numerical.series;omega
  obtain ⟨chosen,hChosen,total⟩:=InitialFormationVM.formation_entry_all_paths A tape src b
    (BFSHeap.base n .input) (BFSHeap.base n .compact) (BFSHeap.base n .raw)
    (BFSHeap.base n .schur) p.mU p.J p.ell p.gamma
    rfl h.context.status h.context.precision h.order h.input h.sample h.scaled h.output h.width
    h.terms h.endpoint h.cap h.gamma h.logTwo h.pi ell1 numerical.uniform numerical.precision
    numerical.word series1 hcap numerical.scaled hv.1 order
  have heapEnd (r:BFSHeap.Region) (hr:r=.input ∨ r=.compact ∨ r=.raw ∨ r=.schur):
      BFSHeap.base n r+2*n*n+1≤M:=by
    have he:=BFSHeap.region_end_lt_capacity n r
    rcases hr with rfl|rfl|rfl|rfl <;> simp only [BFSHeap.length] at he <;> omega
  obtain ⟨steps,hsteps,pc,status,native,through⟩:=InitialFormationVM.formation_entry_natural_bounds A tape src b
    (BFSHeap.base n .input) (BFSHeap.base n .compact) (BFSHeap.base n .raw)
    (BFSHeap.base n .schur) p.mU p.J p.ell M p.gamma
    rfl h.context.status h.context.precision h.order h.input h.sample h.scaled h.output h.width
    h.terms h.endpoint h.cap h.gamma h.logTwo h.pi ell1 numerical.uniform numerical.precision
    numerical.word series1 hcap numerical.scaled hv.1 order res (fun i=>hNat (mainEmbedding_6.naturals i))
    (heapEnd .input (Or.inl rfl)) (heapEnd .compact (Or.inr (Or.inl rfl)))
    (heapEnd .raw (Or.inr (Or.inr (Or.inl rfl)))) (heapEnd .schur (Or.inr (Or.inr (Or.inr rfl))))
  have eq:=active_return_time_unique A tape src 900 0 InitialFormationVM.formation_code_900
    chosen steps total.pc total.status pc status
  subst chosen
  have hf:=kernel_subroutine_call mainEmbedding_6 900 0 InitialFormationVM.formation_code_900
    (fun _ h=>h) A tape s steps h.pc ⟨pc,status⟩
  have cacheNat:∀j,(runFrom mainProgram A tape s steps).naturals (cacheN j)=s.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 6 mainEmbedding_6 (fun _=>rfl) j)
  have flagEq:=(hf.2.2.2.2.2.2.1 ⟨143,by change 143<192;decide⟩)
  have entryEq:=(hf.2.2.2.2.2.2.1 ⟨137,by change 137<192;decide⟩)
  refine ⟨steps,hsteps,⟨main_context_transport s _ n kd kp h.context hf.2.1
    (hf.2.2.2.1.trans (total.precision.trans h.context.precision.symm)) cacheNat,hf.1,?_,?_,?_,cacheNat,?_,?_⟩,?_,?_⟩
  · rw [hf.2.2.2.2.1]
    exact total.bits
  · exact total.flag.imp (fun hh=>flagEq.trans hh) (fun hh=>flagEq.trans hh)
  · exact total.entries.imp (fun hh=>entryEq.trans hh) (fun hh=>entryEq.trans hh)
  · intro j
    exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 6 mainEmbedding_6 (fun _=>rfl) j)
  · intro a hi hg ht ho
    rw [hf.2.2.1]
    exact total.memory a hi hg ht ho
  · exact subroutine_return_naturals_bound mainEmbedding_6 900 0 InitialFormationVM.formation_code_900
      (fun _ h=>h) A tape s steps M h.pc status hNat native
  · exact subroutine_prefix_naturals_bound mainEmbedding_6 900 0 InitialFormationVM.formation_code_900
      (fun _ h=>h) A tape s steps (M^(2^16)) h.pc status
      (fun i=>(hNat i).trans (Nat.le_self_pow (by decide) M)) through

end SchurFormal.MainVM
