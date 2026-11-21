module
public import Schur.GridOffsetsCalls
public import Schur.SamplerCachedPrefixBounds
public import Schur.QRLinkedLiteralBounds
public section
namespace SchurFormal.GridOffsetsVM
open Operational NativeControl.Compiler SamplerWordPairVM RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem grid_pair_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound pairProgram M:=by
  apply linkedProgram_natural_literal_bound pairShape pairConstants pairFallback [pairFirst,pairSecond] M
  · intro pc dst k next hc
    unfold pairFallback at hc
    split at hc <;> cases hc <;> omega
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> exact word_literal_bound M hM

theorem grid_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound gridProgram M:=by
  apply linkedProgram_natural_literal_bound gridShape gridConstants gridFallback gridBlocks M
  · intro pc dst k next hc
    unfold gridFallback at hc
    split at hc <;> cases hc <;> omega
  · intro block hb
    simp only [gridBlocks,List.mem_singleton] at hb
    subst block
    exact grid_pair_literal_bound M hM

theorem grid_initialize_naturals (s:MachineState gridProgram) (M:ℕ)
    (hNat:∀r,s.naturals r≤M) : ∀r,(gridInitialize s).naturals r≤M:=by
  intro r
  simp only [gridInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem grid_entry_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState gridProgram) (start m b M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 16=m) (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (hb:2≤b) (hmb:m≤b)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M) :
    (∀r,(runFrom gridProgram A tape s (10*m+34)).naturals r≤M) ∧
      ∀u,u≤10*m+34 → ∀r,(runFrom gridProgram A tape s u).naturals r≤M^(2^6):=by
  let p:=gridInitialize s
  have p3:p.naturals 3=m:=by simp [p,gridInitialize,hm]
  let q:=runFrom gridProgram A tape p (10*m+29)
  have hq:GridPairReturn tape p q start m b:=grid_pair_call A tape p start m b rfl hs hp p3 hused hcap hb hmb
  have np:=grid_initialize_naturals s M hNat
  have nq:=SamplerEntryVM.linked_pair_natural_bounds gridPairEmbedding (fun _ h=>h)
    A tape p start m b M rfl hs p3 hused hcap hb hmb hp hM np hpow (grid_pair_literal_bound M hM)
  have hInit:=grid_initialize_steps A tape s hpc hs
  have hFinish:=grid_finish_steps A tape q b hq.pc hq.status hq.precision
  have he:runFrom gridProgram A tape s (10*m+34)=gridFinish q b:=by
    rw [show 10*m+34=2+((10*m+29)+3) by omega,runFrom_add,hInit,runFrom_add,hFinish]
  have hSmall (t:MachineState gridProgram) (steps:ℕ) (hsteps:steps≤6) (hn:∀r,t.naturals r≤M) :
      ∀u,u≤steps → ∀r,(runFrom gridProgram A tape t u).naturals r≤M^(2^6):=by
    intro u hu r
    exact runFrom_prefix_naturals_bound A tape t M 6 hM (grid_literal_bound M hM) hn u (by omega) r
  constructor
  · rw [he];exact nq.2
  · rw [show 10*m+34=2+((10*m+29)+3) by omega]
    exact prefix_naturals_append A tape s p 2 ((10*m+29)+3) (M^(2^6)) hInit
      (hSmall s 2 (by decide) hNat)
      (prefix_naturals_append A tape p q (10*m+29) 3 (M^(2^6)) rfl nq.1 (hSmall q 3 (by decide) nq.2))

theorem grid_all_naturals_bound {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState gridProgram) (start m b M:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 16=m) (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (hb:2≤b) (hmb:m≤b)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M) :
    ∀u,∀r,(runFrom gridProgram A tape s u).naturals r≤M^(2^6):=by
  have bounds:=grid_entry_natural_bounds A tape s start m b M hpc hs hp hm hused hcap hb hmb hM hNat hpow
  let p:=gridInitialize s
  have p3:p.naturals 3=m:=by simp [p,gridInitialize,hm]
  let q:=runFrom gridProgram A tape p (10*m+29)
  have hq:GridPairReturn tape p q start m b:=grid_pair_call A tape p start m b rfl hs hp p3 hused hcap hb hmb
  have he:runFrom gridProgram A tape s (10*m+34)=gridFinish q b:=by
    rw [show 10*m+34=2+((10*m+29)+3) by omega,runFrom_add,
      grid_initialize_steps A tape s hpc hs,runFrom_add,grid_finish_steps A tape q b hq.pc hq.status hq.precision]
  have hc:gridProgram.code (runFrom gridProgram A tape s (10*m+34)).pc=.halt 24:=by
    rw [he];exact grid_code_60
  intro u r
  by_cases hu:u≤10*m+34
  · exact bounds.2 u hu r
  · rw [show u=(10*m+34)+(u-(10*m+34)) by omega,runFrom_add,
      runFrom_halt_naturals A tape _ 24 hc]
    exact (bounds.1 r).trans (Nat.le_self_pow (by decide) M)

end SchurFormal.GridOffsetsVM
