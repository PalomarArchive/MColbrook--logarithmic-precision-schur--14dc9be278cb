module
public import Schur.SamplerCachedFront
public import Schur.SamplerCachedPrefixBounds
public import Schur.SamplerCachedNativeBounds
public section
namespace SchurFormal.SamplerEntryVM
open Operational NativeControl.Compiler SamplerWordPairVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem cached_entry_front_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState cachedEntryProgram) (start m ell b M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 20=m) (hell:s.naturals 22=ell)
    (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (hb:2≤b) (hmb:m≤b) (hell1:1≤ell) (hem:ell≤m)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M)
    (hLiteral:NativeLiteralBound cachedEntryProgram M)
    (hPairLiteral:NativeLiteralBound pairProgram M) :
    (∀r,(runFrom cachedEntryProgram A tape s (13*m+3*(m-ell+1)+59)).naturals r≤M) ∧
    ∀t,t≤13*m+3*(m-ell+1)+59 → ∀r,
      (runFrom cachedEntryProgram A tape s t).naturals r≤M^(2^6) := by
  let W:=10*m+41
  let w:=runFrom cachedEntryProgram A tape s W
  have hw:=cached_word_prefix A tape s start m b hpc hs hp hm hused hcap hb hmb
  dsimp only at hw
  obtain ⟨wpc,ws,wb,wp,wm,w18,w19,w8,w9,w3,wz,wo,wf,w20,w21,w22,w13,wpi,w26,w27⟩:=hw
  have hw20:w.naturals 20=m:=w20.trans hm
  have hwell:w.naturals 22=ell:=w22.trans hell
  have hWBounds:=cached_word_prefix_natural_bounds A tape s start m b M
    hpc hs hp hm hused hcap hb hmb hM hNat hpow hLiteral hPairLiteral
  have hNBounds:=cached_native_prelude_natural_bounds A tape w m ell M
    wpc ws w3 hw20 hwell wz wo hell1 hem hM hWBounds.1 hpow hLiteral
  have hCost:13*m+3*(m-ell+1)+59=W+(3*m+3*(m-ell+1)+18):=by dsimp [W];omega
  constructor
  · rw [hCost,runFrom_add]
    exact hNBounds.1
  · rw [hCost]
    exact prefix_naturals_append A tape s w W (3*m+3*(m-ell+1)+18) (M^(2^6))
      rfl hWBounds.2 (fun t ht r=>(hNBounds.2 t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))

end SchurFormal.SamplerEntryVM
