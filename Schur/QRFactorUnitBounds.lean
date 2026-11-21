module
public import Schur.QRFactorSetupBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler QRUnitVM QRAxpyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem factor_unit_call_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width src dst:ℕ) (k:Fin width) (M:ℕ) (hb:2≤b)
    (hpc:s.pc=320) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 16=width) (hsrc:s.naturals 17=src)
    (hdst:s.naturals 18=dst) (hk:s.naturals 19=k.val)
    (hd:QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hi:StorageInvariant s) (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrcEnd:src+2*width+1≤M) (hdstEnd:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    ∃steps,steps≤128*(width+1) ∧
      FactorCallFrame s (runFrom factorProgram A tape s steps) ∧
      (runFrom factorProgram A tape s steps).pc=570 ∧
      (runFrom factorProgram A tape s steps).naturals 23=0 ∧
      (∀r,(runFrom factorProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  let e:=factorUnitEmbedding factorFallback
  let u:=projectState e.toRegisterEmbedding 0 s
  have hfit:=runFrom_storageFits factorProgram A tape s hi 0 b hp
  obtain ⟨steps,hSteps,he⟩:=unit_entry_return A tape u b width src dst k hb rfl hs hp hm hsrc hdst hk
    hd (fun j _=>⟨hfit.2.2 _,hfit.2.2 _⟩)
  let v:=runFrom unitProgram A tape u steps
  have hv:unitResult width dst v=some (qrRoundedHouseholderUnit b k (unitVector width s.memory src)):=
    he.value.trans (unitCheckedValue_of_small b hb k _ hsmall)
  have hflag:v.naturals 23=0:=by
    by_contra h
    simp [unitResult,h] at hv
  have hf:=factor_call_transfer e (by decide)
    (by intro i;change 0+i.val=i.val;omega) 250 0 rfl (fun _ h=>h)
    A tape s steps hpc ⟨he.pc,he.status,he.precision.trans hp.symm,he.usedBits⟩
  have bounds:=linked_qr_unit_natural_bounds e (fun _ h=>h) A tape s b width src dst k M steps
    hb hpc hs hp hm hsrc hdst hk hM hNat hsrcEnd hdstEnd hLiteral he.pc he.status
  refine ⟨steps,hSteps,hf.1,hf.2.1,(hf.2.2.2.2 23).trans hflag,bounds.2,?_⟩
  exact fun t ht r=>(bounds.1 t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))

end SchurFormal.QRFactorVM
