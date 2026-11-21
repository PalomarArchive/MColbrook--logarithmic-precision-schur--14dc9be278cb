module
public import Schur.SamplerCachedPolar
public import Schur.SamplerLinkedElementaryBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerTrigVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem cached_angle_naturals (s : MachineState cachedEntryProgram) (b M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedAngleReady s b).naturals r≤M := by
  intro r
  simp only [cachedAngleReady,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem cached_after_cos_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedAfterCos s).naturals r≤M := by
  intro r
  simp only [cachedAfterCos,Function.update_apply]
  split_ifs <;> first | omega | exact hNat _

theorem cached_polar_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (b J M : ℕ)
    (hb:2≤b) (hJpos:1≤J)
    (hpc:s.pc=263) (hs:s.status=.running) (hp:s.precision=some b)
    (hz:s.naturals 17=0) (hJ:s.naturals 21=J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hbudget:(2*J+4)^2≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hTrigLiteral:nativeLiteralBudget trigProgram+2≤M) :
    (∀r,(runFrom cachedEntryProgram A tape s (24*J+21)).naturals r≤M) ∧
    ∀t,t≤24*J+21 → ∀r,(runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^16) := by
  let L:=12*(J-1)+15
  let p:=cachedAngleReady s b
  have pJ:p.naturals 4=J:=by simpa [p,cachedAngleReady] using hJ
  have po:p.naturals 7=0:=by simp [p,cachedAngleReady]
  have hPNat:=cached_angle_naturals s b M hNat
  have hc:=entry_cos_call cachedEntryFallback A tape p b J hb hJpos
    (realValue (p.reals 6)) rfl hs hp pJ po rfl hscaled
  let f:=runFrom cachedEntryProgram A tape p L
  have fpc:f.pc=298:=hc.2.1
  have fs:f.status=.running:=hc.1.status
  have fp:f.precision=some b:=hc.1.precision.trans hp
  have fz:f.naturals 17=0:=(hc.1.naturals 17 (by decide)).trans hz
  have fJ:f.naturals 21=J:=(hc.1.naturals 21 (by decide)).trans hJ
  have hFBounds:=linked_trig_natural_bounds (entryCosEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape p b J 0 M rfl hs hp hb pJ po (by decide)
    hM hPNat hbudget hTrigLiteral
  let q:=cachedAfterCos f
  have qJ:q.naturals 4=J:=by simpa [q,cachedAfterCos] using fJ
  have qo:q.naturals 7=1:=by simp [q,cachedAfterCos]
  have hQNat:=cached_after_cos_naturals f M hM hFBounds.2
  have hsin:=entry_sin_call cachedEntryFallback A tape q b J hb hJpos
    (realValue (q.reals 6)) rfl fs fp qJ qo rfl hscaled
  let g:=runFrom cachedEntryProgram A tape q L
  have gpc:g.pc=338:=hsin.2.1
  have gs:g.status=.running:=hsin.1.status
  have gp:g.precision=some b:=hsin.1.precision.trans fp
  have hGBounds:=linked_trig_natural_bounds (entrySinEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape q b J 1 M rfl fs fp hb qJ qo (by decide)
    hM hQNat hbudget hTrigLiteral
  have hInit:=cached_angle_steps A tape s b hb hpc hs hp hz
  have hMiddle:=cached_after_cos_steps A tape f fpc fs fz
  have hFinish:=cached_polar_finish_steps A tape g b gpc gs gp
  have hRun:runFrom cachedEntryProgram A tape s (6+(L+(5+(L+4))))=cachedPolarFinish g b:=by
    rw [runFrom_add,hInit,runFrom_add,runFrom_add,hMiddle,runFrom_add,hFinish]
  have hCost:24*J+21=6+(L+(5+(L+4))):=by dsimp [L];omega
  constructor
  · rw [hCost,hRun]
    exact hGBounds.2
  · have hSmall (u:MachineState cachedEntryProgram) (v:ℕ) (hv:v≤16)
        (hU:∀r,u.naturals r≤M) :
        ∀t,t≤v → ∀r,(runFrom cachedEntryProgram A tape u t).naturals r≤M^(2^16):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape u M v hM hLiteral hU t ht r).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hv))
    have hLast:=prefix_naturals_append A tape q g L 4 (M^(2^16)) rfl
      hGBounds.1 (hSmall g 4 (by decide) hGBounds.2)
    have hMid:=prefix_naturals_append A tape f q 5 (L+4) (M^(2^16))
      hMiddle (hSmall f 5 (by decide) hFBounds.2) hLast
    have hFirst:=prefix_naturals_append A tape p f L (5+(L+4)) (M^(2^16))
      rfl hFBounds.1 hMid
    rw [hCost]
    exact prefix_naturals_append A tape s p 6 (L+(5+(L+4))) (M^(2^16))
      hInit (hSmall s 6 (by decide) hNat) hFirst

end SchurFormal.SamplerEntryVM
