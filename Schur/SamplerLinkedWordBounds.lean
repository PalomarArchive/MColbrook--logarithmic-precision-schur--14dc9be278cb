module
public import Schur.SamplerSeriesReset
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem linked_word_natural_bounds {Q : Program}
    (e : SubroutineEmbedding wordProgram Q) (hactive:∀pc,pc≠15 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState Q) (start m b M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hm:s.naturals (e.naturals 3)=m) (hused:s.usedBits=start)
    (hcap:start+m≤cap) (hb:2≤b) (hp:s.precision=some b)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^m≤M) :
    (∀t,t≤5*m+10 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^6)) ∧
    ∀r,(runFrom Q A tape s (5*m+10)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hReturn:=word_sample_return_steps A tape src start m b rfl hs hm hused hcap hb hp
  have hStatus:(runFrom wordProgram A tape src (5*m+10)).status=.running:=by
    rw [hReturn]
    exact word_sample_return_status tape start m b src hs hm
  constructor
  · apply subroutine_prefix_naturals_bound e 15 5 rfl hactive A tape s (5*m+10)
      (M^(2^6)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact word_entry_prefix_naturals A tape src start m b M rfl hs hm hused hcap
        hb hp hM hsrcNat hpow
  · exact subroutine_return_naturals_bound e 15 5 rfl hactive A tape s (5*m+10)
      M hpc hStatus hNat
      (word_entry_return_naturals A tape src start m b M rfl hs hm hused hcap
        hb hp hM hsrcNat hpow)

end SchurFormal.Operational
