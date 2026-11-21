module
public import Schur.SamplerCachedNativePrelude
public import Schur.SamplerLinkedElementaryBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem cached_power_middle_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hd:s.naturals 20-s.naturals 22+1≤M) :
    ∀r,(cachedPowerMiddle s).naturals r≤M := by
  intro r
  simp only [cachedPowerMiddle,Function.update_apply]
  split_ifs <;> first | exact hd | exact hNat _

theorem cached_bounds_naturals (s : MachineState cachedEntryProgram) (M : ℕ)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(cachedBounds s).naturals r≤M := by
  intro r
  simp only [cachedBounds,Function.update_apply]
  split_ifs <;> first | exact (Nat.sub_le _ _).trans (hNat 24) | exact hNat _

theorem cached_native_prelude_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState cachedEntryProgram) (m ell M : ℕ)
    (hpc:s.pc=60) (hs:s.status=.running)
    (hm:s.naturals 3=m) (hm20:s.naturals 20=m) (hell:s.naturals 22=ell)
    (hz:s.naturals 17=0) (ho:s.naturals 16=1)
    (hell1:1≤ell) (hem:ell≤m)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M) :
    (∀r,(runFrom cachedEntryProgram A tape s (3*m+3*(m-ell+1)+18)).naturals r≤M) ∧
    ∀t,t≤3*m+3*(m-ell+1)+18 → ∀r,
      (runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^5) := by
  let d:=m-ell+1
  have hd:d≤m:=by dsimp [d];omega
  have hmM:m≤M:=by simpa only [hm] using hNat 3
  have hpowD:2^d≤M:=(Nat.pow_le_pow_right (by decide) hd).trans hpow
  have he:=entry_powerM_call cachedEntryFallback A tape s m hpc hs hm
  let f:=runFrom cachedEntryProgram A tape s (3*m+5)
  have fpc:f.pc=67:=he.2.1
  have fs:f.status=.running:=he.1.status
  have fz:f.naturals 17=0:=(he.1.naturals 17 (by decide)).trans hz
  have fo:f.naturals 16=1:=(he.1.naturals 16 (by decide)).trans ho
  have fm:f.naturals 20=m:=(he.1.naturals 20 (by decide)).trans hm20
  have fe:f.naturals 22=ell:=(he.1.naturals 22 (by decide)).trans hell
  have hFBounds:=linked_power_natural_bounds (entryPowerMEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape s m M hpc hs hm hM hNat hpow
  have hFNat:∀r,f.naturals r≤M:=hFBounds (3*m+5) le_rfl
  let q:=cachedPowerMiddle f
  have qm:q.naturals 3=d:=by simp [q,cachedPowerMiddle,fm,fe,d]
  have hQNat:=cached_power_middle_naturals f M hFNat (by rw [fm,fe];exact hd.trans hmM)
  have hD:=entry_powerD_call cachedEntryFallback A tape q d rfl fs qm
  let g:=runFrom cachedEntryProgram A tape q (3*d+5)
  have gpc:g.pc=87:=hD.2.1
  have gs:g.status=.running:=hD.1.status
  have gz:g.naturals 17=0:=by
    have h: q.naturals 17=f.naturals 17:=by simp [q,cachedPowerMiddle]
    exact (hD.1.naturals 17 (by decide)).trans (h.trans fz)
  have hGBounds:=linked_power_natural_bounds (entryPowerDEmbedding cachedEntryFallback)
    (fun _ h=>h) A tape q d M rfl fs qm hM hQNat hpowD
  have hGNat:∀r,g.naturals r≤M:=hGBounds (3*d+5) le_rfl
  have hMiddle:=cached_power_middle_steps A tape f fpc fs fz fo
  have hFinish:=cached_bounds_steps A tape g gpc gs gz
  have hRun:runFrom cachedEntryProgram A tape s
      ((3*m+5)+(5+((3*d+5)+3)))=cachedBounds g:=by
    rw [runFrom_add,runFrom_add,hMiddle,runFrom_add,hFinish]
  have hCost:3*m+3*(m-ell+1)+18=(3*m+5)+(5+((3*d+5)+3)):=by dsimp [d];omega
  constructor
  · rw [hCost,hRun]
    exact cached_bounds_naturals g M hGNat
  · have hLast:∀t,t≤3 → ∀r,(runFrom cachedEntryProgram A tape g t).naturals r≤M^(2^5):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape g M 3 hM hLiteral hGNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have hDTail:=prefix_naturals_append A tape q g (3*d+5) 3 (M^(2^5)) rfl
      (fun t ht r=>(hGBounds t ht r).trans (Nat.le_self_pow (by decide) M)) hLast
    have hMiddlePrefix:=runFrom_prefix_naturals_bound A tape f M 5 hM hLiteral hFNat
    have hMiddleTail:=prefix_naturals_append A tape f q 5 ((3*d+5)+3) (M^(2^5))
      hMiddle hMiddlePrefix hDTail
    rw [hCost]
    exact prefix_naturals_append A tape s f (3*m+5) (5+((3*d+5)+3)) (M^(2^5))
      rfl (fun t ht r=>(hFBounds t ht r).trans (Nat.le_self_pow (by decide) M)) hMiddleTail

end SchurFormal.SamplerEntryVM
