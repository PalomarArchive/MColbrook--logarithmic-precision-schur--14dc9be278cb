module
public import Schur.SamplerConstantPrep
public import Schur.SamplerLinkedElementaryBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerLogVM SamplerAtanVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem prep_initialize_naturals (s : MachineState constantPrepProgram) (b M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(prepInitialize s b).naturals r≤M := by
  intro r
  simp only [prepInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem prep_after_log_naturals (s : MachineState constantPrepProgram) (M : ℕ)
    (hM:256≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(prepAfterLog s).naturals r≤M := by
  intro r
  simp only [prepAfterLog,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem prep_after_atan_five_naturals (s : MachineState constantPrepProgram) (M : ℕ)
    (hM:256≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(prepAfterAtanFive s).naturals r≤M := by
  intro r
  simp only [prepAfterAtanFive,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem constant_prep_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState constantPrepProgram) (b J M : ℕ)
    (hb:2≤b) (hJ32:32≤J)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hJ:s.naturals 21=J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hM:256≤M) (hNat:∀r,s.naturals r≤M) (hbudget:2*J+2≤M)
    (hLiteral:NativeLiteralBound constantPrepProgram M)
    (hLogLiteral:NativeLiteralBound logProgram M)
    (hAtanLiteral:NativeLiteralBound atanProgram M) :
    (∀r,(runFrom constantPrepProgram A tape s (33*J+61)).naturals r≤M) ∧
    ∀t,t≤33*J+61 → ∀r,(runFrom constantPrepProgram A tape s t).naturals r≤M^(2^11) := by
  have hM2:2≤M:=by omega
  have htwo:realValue (roundBits b 2)=2:=by
    simpa only [zpow_one] using roundBits_exact_powerTwo b hb 1
  let L:=11*J+15
  let K:=11*J+14
  let p:=prepInitialize s b
  have pJ:p.naturals 4=J:=by simpa [p,prepInitialize] using hJ
  have pV:realValue (p.reals 5)=2:=by simp [p,prepInitialize,htwo]
  have pl:=entry_logV_call constantPrepFallback A tape p b J hb 2
    rfl hs hp pJ pV (by norm_num) (by norm_num) hscaled
  let f:=runFrom constantPrepProgram A tape p L
  have fpc:f.pc=156:=pl.2.1
  have fs:f.status=.running:=pl.1.status
  have fp:f.precision=some b:=pl.1.precision.trans hp
  have fzero:f.naturals 17=0:=pl.1.naturals 17 (by decide)
  have fJ:f.naturals 21=J:=(pl.1.naturals 21 (by decide)).trans hJ
  have hPNat:=prep_initialize_naturals s b M hNat
  have hFBounds:=linked_log_natural_bounds (entryLogVEmbedding constantPrepFallback)
    (fun _ h=>h) A tape p b J M rfl hs hp hb pJ
    (by change -1<realValue (p.reals 5);rw [pV];norm_num)
    hM2 hPNat hbudget hLogLiteral
  let q:=prepAfterLog f
  have qJ:q.naturals 4=J:=by simpa [q,prepAfterLog] using fJ
  have qD:q.naturals 7=5:=by simp [q,prepAfterLog]
  have qa:=entry_atanFive_call constantPrepFallback A tape q b J hb hJ32
    rfl fs fp qJ qD hscaled
  let g:=runFrom constantPrepProgram A tape q K
  have gpc:g.pc=226:=qa.2.1
  have gs:g.status=.running:=qa.1.status
  have gp:g.precision=some b:=qa.1.precision.trans fp
  have gzero:g.naturals 17=0:=(qa.1.naturals 17 (by decide)).trans fzero
  have gJ:g.naturals 21=J:=(qa.1.naturals 21 (by decide)).trans fJ
  have hQNat:=prep_after_log_naturals f M hM hFBounds.2
  have hGBounds:=linked_atan_natural_bounds (entryAtanFiveEmbedding constantPrepFallback)
    (fun _ h=>h) A tape q b J M rfl fs fp hb qJ
    (by change 0<q.naturals 7;rw [qD];decide)
    hM2 hQNat hbudget hAtanLiteral
  let r:=prepAfterAtanFive g
  have rJ:r.naturals 4=J:=by simpa [r,prepAfterAtanFive] using gJ
  have rD:r.naturals 7=239:=by simp [r,prepAfterAtanFive]
  have ra:=entry_atan239_call constantPrepFallback A tape r b J hb hJ32
    rfl gs gp rJ rD hscaled
  let h:=runFrom constantPrepProgram A tape r K
  have hpc':h.pc=256:=ra.2.1
  have hstatus:h.status=.running:=ra.1.status
  have hprecision:h.precision=some b:=ra.1.precision.trans gp
  have hRNat:=prep_after_atan_five_naturals g M hM hGBounds.2
  have hHBounds:=linked_atan_natural_bounds (entryAtan239Embedding constantPrepFallback)
    (fun _ h=>h) A tape r b J M rfl gs gp hb rJ
    (by change 0<r.naturals 7;rw [rD];decide)
    hM2 hRNat hbudget hAtanLiteral
  have hInit:=prep_initialize_steps A tape s b hpc hs hp
  have hMiddle1:=prep_after_log_steps A tape f fpc fs fzero
  have hMiddle2:=prep_after_atan_five_steps A tape g gpc gs gzero
  have hFinish:=prep_finish_steps A tape h b hb hpc' hstatus hprecision
  have hCost:33*J+61=3+(L+(4+(K+(4+(K+7))))):=by dsimp [L,K];omega
  have hRun:runFrom constantPrepProgram A tape s (3+(L+(4+(K+(4+(K+7))))))=
      prepFinish h b:=by
    rw [runFrom_add,hInit,runFrom_add,runFrom_add,hMiddle1,runFrom_add,
      runFrom_add,hMiddle2,runFrom_add,hFinish]
  constructor
  · rw [hCost,hRun]
    exact hHBounds.2
  · have hSmall (u:MachineState constantPrepProgram) (v:ℕ) (hv:v≤11)
        (hU:∀r,u.naturals r≤M) :
        ∀t,t≤v → ∀r,(runFrom constantPrepProgram A tape u t).naturals r≤M^(2^11):=by
      intro t ht reg
      exact (runFrom_prefix_naturals_bound A tape u M v hM2 hLiteral hU t ht reg).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
    have hTail:=prefix_naturals_append A tape r h K 7 (M^(2^11))
      rfl hHBounds.1 (hSmall h 7 (by decide) hHBounds.2)
    have hTail1:=prefix_naturals_append A tape g r 4 (K+7) (M^(2^11))
      hMiddle2 (hSmall g 4 (by decide) hGBounds.2) hTail
    have hTail2:=prefix_naturals_append A tape q g K (4+(K+7)) (M^(2^11))
      rfl hGBounds.1 hTail1
    have hTail3:=prefix_naturals_append A tape f q 4 (K+(4+(K+7))) (M^(2^11))
      hMiddle1 (hSmall f 4 (by decide) hFBounds.2) hTail2
    have hTail4:=prefix_naturals_append A tape p f L (4+(K+(4+(K+7)))) (M^(2^11))
      rfl hFBounds.1 hTail3
    rw [hCost]
    exact prefix_naturals_append A tape s p 3 (L+(4+(K+(4+(K+7))))) (M^(2^11))
      hInit (hSmall s 3 (by decide) hNat) hTail4

end SchurFormal.SamplerEntryVM

