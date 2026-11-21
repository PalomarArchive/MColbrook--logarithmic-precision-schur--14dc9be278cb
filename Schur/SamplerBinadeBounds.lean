module
public import Schur.SamplerBinadeExecution
public import Schur.RandomWordFinish
public import Schur.NativeReturnBounds
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerBinadeVM
open Operational NativeControl.Compiler SelectorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem binade_initialize_naturals (s : MachineState binadeProgram) (M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hword:s.naturals 11+1≤M) :
    ∀r,(binadeInitialize s).naturals r≤M := by
  intro r
  simp only [binadeInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem binade_finish_naturals (s : MachineState binadeProgram) (b M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(binadeFinish s b).naturals r≤M := by
  intro r
  simp only [binadeFinish,Function.update_apply]
  split_ifs
  · exact (Nat.sub_le _ _).trans (hNat 12)
  · exact hNat r

theorem binade_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState binadeProgram) (b j m M : ℕ)
    (hb:2≤b) (hjpos:0<j) (hj:j<2^m) (hmb:m≤b)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hjreg:s.naturals 11=j) (hmreg:s.naturals 12=m)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hbudget:6*(j+1)≤M) (hLiteral:NativeLiteralBound binadeProgram M) :
    (∀r,(runFrom binadeProgram A tape s (4*Nat.log2 j+17)).naturals r≤M) ∧
    ∀t,t≤4*Nat.log2 j+17 → ∀r,(runFrom binadeProgram A tape s t).naturals r≤M^(2^8) := by
  let L:=4*Nat.log2 j+5
  let pre:=binadeInitialize s
  let src:=projectState binadeEmbedding.toRegisterEmbedding 0 pre
  let mid:=runFrom binadeProgram A tape pre L
  have hPreNat:=binade_initialize_naturals s M hM hNat (by rw [hjreg];omega)
  have hnum:pre.naturals 14=j+1:=by simp [pre,binadeInitialize,hjreg]
  have hden:pre.naturals 3=2:=by simp [pre,binadeInitialize]
  have hbase:pre.naturals 4=2:=by simp [pre,binadeInitialize]
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hPreNat (binadeEmbedding.naturals r)
  have hSourceBound:∀t,∀r,(runFrom selectorProgram A tape src t).naturals r≤M:=by
    apply selector_entry_all_naturals_bound A tape src (j+1) 2 1 M
      (by omega) (by decide) (by decide) rfl hs hnum hden
    · exact hbase
    · exact hsrcNat
    · nlinarith [hbudget]
  have hloop:=binade_selector_loop A tape pre j hjpos rfl hs hnum hden hbase
  dsimp only at hloop
  obtain ⟨hmidpc,hmids,hmidp,hmidmem,hmidbits,hmidk,hmidpower⟩:=hloop
  have hSourceStatus:(runFrom selectorProgram A tape src L).status=.running:=
    (binade_selector_returns A tape j hjpos src rfl hs hnum hden hbase).1
  have hLinked:∀t,t≤L → ∀r,(runFrom binadeProgram A tape pre t).naturals r≤M:=by
    apply subroutine_prefix_naturals_bound binadeEmbedding 9 5 rfl (fun _ h=>h)
      A tape pre L M rfl hSourceStatus hPreNat
    exact fun t _ r=>hSourceBound t r
  have hMidNat:∀r,mid.naturals r≤M:=hLinked L le_rfl
  have hpow:realValue (roundBits b ((mid.naturals 6:ℕ):ℝ))≠0:=by
    rw [hmidpower,RandomWordVM.roundBits_power_nat b (Nat.log2 j) hb]
    positivity
  have hFinish:=binade_finish_steps A tape mid b hmidpc hmids (hmidp.trans hp) hpow
  have hInit:=binade_initialize_steps A tape s hpc hs
  have hRun:runFrom binadeProgram A tape s (4+(L+8))=binadeFinish mid b:=by
    rw [runFrom_add,hInit,runFrom_add,hFinish]
  have hCost:4*Nat.log2 j+17=4+(L+8):=by dsimp [L];omega
  constructor
  · rw [hCost,hRun]
    exact binade_finish_naturals mid b M hMidNat
  · have hFirst:∀t,t≤4 → ∀r,(runFrom binadeProgram A tape s t).naturals r≤M^(2^8):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 4 hM hLiteral hNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hLast:=runFrom_prefix_naturals_bound A tape mid M 8 hM hLiteral hMidNat
    have hRest:=prefix_naturals_append A tape pre mid L 8 (M^(2^8)) rfl
      (fun t ht r=>(hLinked t ht r).trans (Nat.le_self_pow (by decide) M)) hLast
    rw [hCost]
    exact prefix_naturals_append A tape s pre 4 (L+8) (M^(2^8)) hInit hFirst hRest

end SchurFormal.SamplerBinadeVM
