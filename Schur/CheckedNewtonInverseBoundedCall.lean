module
public import Schur.CheckedNewtonAllPathInverse
public import Schur.InverseQRLinkedBounds
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.QRFactorVM SchurFormal.QRApplyVM
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem inverse_call_all_paths_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (b m ybase rbase ubase xbase scratch M : ℕ)
    (hb : 2≤b) (hm : 1≤m)
    (hyr : ybase+2*m*m≤rbase) (hru : rbase+2*m*m≤ubase)
    (hus : ubase+2*m*m+2*m≤scratch) (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 64=m) (hi : s.naturals 65=ybase)
    (hr : s.naturals 66=rbase) (hu : s.naturals 67=ubase)
    (hx : s.naturals 68=xbase) (ht : s.naturals 69=scratch) (storage : StorageInvariant s)
    (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hroom : applyWorkspaceEnd m (factorApplyWork m scratch)+1≤M)
    (hX : xbase+2*m*m≤M) :
    ∃steps≤8192*(m+1)^3,
      let t:=runFrom newtonProgram A tape s steps
      NewtonCallFrame s t ∧ t.pc=2300 ∧ (t.naturals 79=0 ∨ t.naturals 79=1) ∧
      (∀a,(a<rbase ∨ rbase+2*m*m≤a)→(a<ubase ∨ ubase+2*m*m≤a)→
        (a<xbase ∨ xbase+2*m*m≤a)→FactorScratchOutside m scratch a→t.memory a=s.memory a) ∧
      (∀r,t.naturals r≤M) ∧
      ∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M^(2^64) := by
  let e:=inverseBlockEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,precision,bits,flag,outside⟩:=
    InverseQRVM.inverse_entry_all_paths_frame A tape src b m ybase rbase ubase xbase scratch hb hm
      hyr hru hus hsmall rfl hs hp hw hi hr hu hx ht
      (projectState_storageInvariant e.toRegisterEmbedding 0 s storage)
  have lowR : ∀i,(e.reals i).val<32:=by
    intro i;change 0+i.val<32;have hi:i.val<32:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<96:=by
    intro i;change 0+i.val<96;have hi:i.val<96:=i.isLt;omega
  have frame:=call_frame e lowR lowN 2100 0 InverseQRVM.inverse_code_2100 (fun _ h=>h)
    A tape s steps hpc ⟨pc,status,precision.trans hp.symm,bits⟩
  have bounds:=linked_inverse_qr_natural_bounds e (fun _ h=>h) A tape s b m ybase rbase ubase xbase scratch M steps
    hb hm hyr hru hus hsmall hpc hs hp hw hi hr hu hx ht storage hM hNat hroom hX pc status
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_,bounds.2,bounds.1⟩
  · rcases flag with h|h
    · exact Or.inl ((frame.2.2.2 79).trans h)
    · exact Or.inr ((frame.2.2.2 79).trans h)
  · intro a haR haU haX haS
    rw [frame.2.2.1]
    exact outside a haR haU haX haS

#print axioms inverse_call_all_paths_bounded
end SchurFormal.CheckedNewtonVM
