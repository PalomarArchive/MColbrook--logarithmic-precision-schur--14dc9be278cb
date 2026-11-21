module
public import Schur.SamplerWordPairExecution
public import Schur.SamplerLinkedWordBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerWordPairVM
open Operational NativeControl.Compiler RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem pair_initialize_naturals (s : MachineState pairProgram) (M : ℕ)
    (h:∀r,s.naturals r≤M) : ∀r,(pairInitialize s).naturals r≤M := by
  intro r
  simp only [pairInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem pair_middle_naturals (s : MachineState pairProgram) (M : ℕ)
    (h:∀r,s.naturals r≤M) : ∀r,(pairMiddle s).naturals r≤M := by
  intro r
  simp only [pairMiddle,Function.update_apply]
  split_ifs <;> exact h _

theorem pair_finish_naturals (s : MachineState pairProgram) (M : ℕ)
    (h:∀r,s.naturals r≤M) : ∀r,(pairFinish s).naturals r≤M := by
  intro r
  simp only [pairFinish,Function.update_apply]
  split_ifs <;> exact h _

theorem pair_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState pairProgram) (start m b M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running)
    (hm:s.naturals 3=m) (hused:s.usedBits=start)
    (hcap:start+2*m≤cap) (hb:2≤b) (hmb:m≤b) (hp:s.precision=some b)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M)
    (hLiteral:NativeLiteralBound pairProgram M) :
    (∀r,(runFrom pairProgram A tape s (10*m+29)).naturals r≤M) ∧
    ∀t,t≤10*m+29 → ∀r,(runFrom pairProgram A tape s t).naturals r≤M^(2^6) := by
  let k:=5*m+10
  let p:=pairInitialize s
  have phm:p.naturals 3=m:=by simpa [p,pairInitialize] using hm
  have hcap1:start+m≤cap:=by omega
  have hcap2:(start+m)+m≤cap:=by omega
  have hfirst:=word_linked_return pairFirstEmbedding (fun _ h=>h)
    A tape p start m b rfl hs phm hused hcap1 hb hmb hp
  dsimp only at hfirst
  let f:=runFrom pairProgram A tape p k
  change f.pc=17 ∧ f.status=.running ∧ f.precision=some b ∧
    f.usedBits=start+m ∧ f.memory=p.memory ∧ f.naturals 3=m ∧
    f.naturals 5=readWord tape start m ∧
    realValue (f.reals 0)=(readWord tape start m:ℝ)/(2:ℝ)^m at hfirst
  obtain ⟨fpc,fs,fp,fb,fmem,fm,fw,fv⟩:=hfirst
  have hfFrame:=word_linked_outside_frame pairFirstEmbedding (fun _ h=>h)
    A tape p start m b rfl hs phm hused hcap1 hb hp
  have hz1:f.naturals 10=0:=by
    have hf:=hfFrame.2 (⟨10,by decide⟩:Fin 13) (by
      intro i he
      have hv:=congrArg Fin.val he
      change 0+i.val=10 at hv
      have hi:i.val<10:=i.isLt
      omega)
    simpa [f,k,p,pairInitialize] using hf
  have hPNat:=pair_initialize_naturals s M hNat
  have hFBounds:=linked_word_natural_bounds pairFirstEmbedding (fun _ h=>h)
    A tape p start m b M rfl hs phm hused hcap1 hb hp hM hPNat hpow
  let q:=pairMiddle f
  have qm:q.naturals 3=m:=by simpa [q,pairMiddle] using fm
  have qs:q.status=.running:=fs
  have qp:q.precision=some b:=fp
  have qb:q.usedBits=start+m:=fb
  have hQNat:=pair_middle_naturals f M hFBounds.2
  have hsecond:=word_linked_return pairSecondEmbedding (fun _ h=>h)
    A tape q (start+m) m b rfl qs qm qb hcap2 hb hmb qp
  dsimp only at hsecond
  let g:=runFrom pairProgram A tape q k
  change g.pc=36 ∧ g.status=.running ∧ g.precision=some b ∧
    g.usedBits=(start+m)+m ∧ g.memory=q.memory ∧ g.naturals 3=m ∧
    g.naturals 5=readWord tape (start+m) m ∧
    realValue (g.reals 0)=(readWord tape (start+m) m:ℝ)/(2:ℝ)^m at hsecond
  obtain ⟨gpc,gs,gp,gb,gmem,gm,gw,gv⟩:=hsecond
  have hgFrame:=word_linked_outside_frame pairSecondEmbedding (fun _ h=>h)
    A tape q (start+m) m b rfl qs qm qb hcap2 hb qp
  have hz2:g.naturals 10=0:=by
    have hf:=hgFrame.2 (⟨10,by decide⟩:Fin 13) (by
      intro i he
      have hv:=congrArg Fin.val he
      change 0+i.val=10 at hv
      have hi:i.val<10:=i.isLt
      omega)
    simpa [g,k,q,pairMiddle,hz1] using hf
  have hGBounds:=linked_word_natural_bounds pairSecondEmbedding (fun _ h=>h)
    A tape q (start+m) m b M rfl qs qm qb hcap2 hb qp hM hQNat hpow
  have hFinalNat:=pair_finish_naturals g M hGBounds.2
  have hInit:=pair_initialize_steps A tape s hpc hs
  have hMiddle:=pair_middle_steps A tape f fpc fs hz1
  have hFinish:=pair_finish_steps A tape g gpc gs hz2
  have hRun:runFrom pairProgram A tape s (2+(k+(4+(k+3))))=pairFinish g:=by
    rw [runFrom_add,hInit,runFrom_add,runFrom_add,hMiddle,runFrom_add,hFinish]
  have hCost:10*m+29=2+(k+(4+(k+3))):=by dsimp [k];omega
  constructor
  · rw [hCost,hRun]
    exact hFinalNat
  · have hSmall (u:MachineState pairProgram) (v:ℕ) (hv:v≤6)
        (hU:∀r,u.naturals r≤M) :
        ∀t,t≤v → ∀r,(runFrom pairProgram A tape u t).naturals r≤M^(2^6):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape u M v hM hLiteral hU t ht r).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
    have hTail:=prefix_naturals_append A tape q g k 3 (M^(2^6)) rfl
      hGBounds.1 (hSmall g 3 (by decide) hGBounds.2)
    have hMidTail:=prefix_naturals_append A tape f q 4 (k+3) (M^(2^6))
      hMiddle (hSmall f 4 (by decide) hFBounds.2) hTail
    have hWordTail:=prefix_naturals_append A tape p f k (4+(k+3)) (M^(2^6))
      rfl hFBounds.1 hMidTail
    rw [hCost]
    exact prefix_naturals_append A tape s p 2 (k+(4+(k+3))) (M^(2^6))
      hInit (hSmall s 2 (by decide) hNat) hWordTail

end SchurFormal.SamplerWordPairVM
