module
public import Schur.LocalSplitNewtonCall
public import Schur.CheckedNewtonLinkedBounds
public import Schur.LocalSplitNaturalRoom
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace SchurFormal.CheckedNewtonVM
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
theorem split_newton_all_paths_bounded_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=400) (hs : s.status=.running) (hp : s.precision=some b)
    (hmN : s.naturals 96=p.m) (hy : s.naturals 97=yBase p.work p.m)
    (hr : s.naturals 98=inverseR p.work p.m) (hu : s.naturals 99=inverseU p.work p.m)
    (hx : s.naturals 100=inverseX p.work p.m) (hw : s.naturals 101=inverseScratch p.work p.m)
    (hN : s.naturals 102=p.count)
    (hlo : realValue (s.reals 32)=-(p.R^100/4)) (hhi : realValue (s.reals 33)=p.R^100/4)
    (storage : StorageInvariant s)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hroom : envelope p.work p.m≤M) :
    ∃steps,steps≤p.count*(32768*(p.m+1)^3)+12*p.m*p.m+22 ∧
      let t := runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=2899 ∧ t.naturals 108≤1 ∧ StorageInvariant t ∧
        (∀a,NewtonMemoryOutside p.m (yBase p.work p.m) (inverseR p.work p.m)
        (inverseU p.work p.m) (inverseX p.work p.m) (inverseScratch p.work p.m) a→t.memory a=s.memory a) ∧
        (∀r,t.naturals r≤M) ∧ (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64)) := by
  let e := newtonEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have layout := inverse_layout p.work p.m
  have srcStorage := projectState_storageInvariant e.toRegisterEmbedding 0 s storage
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [newton_embedding_reals];exact i.isLt
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [newton_embedding_naturals];exact i.isLt
  obtain ⟨steps,hsteps,result,outside⟩ := newton_entry_all_paths A tape src b (yBase p.work p.m) (inverseR p.work p.m) (inverseU p.work p.m)
    (inverseX p.work p.m) (inverseScratch p.work p.m) p.count p.R
    hb hm layout.1 layout.2.1 layout.2.2.2 layout.2.2.1 hsmall
      rfl hs hp hmN hy hr hu hx hw hN hlo hhi srcStorage
  have frame := split_call_frame e lowR lowN 2499 0 newton_program_return (fun _ h=>h)
    A tape s steps hpc ⟨result.pc,result.status,result.precision,result.bits⟩
  have room:=split_inverse_natural_room p.work p.m M hroom
  have bounds:=linked_checked_newton_natural_bounds e (fun _ h=>h) A tape s b
    (yBase p.work p.m) (inverseR p.work p.m) (inverseU p.work p.m) (inverseX p.work p.m)
    (inverseScratch p.work p.m) p.count p.R hb hm layout.1 layout.2.1 layout.2.2.2 layout.2.2.1 hsmall
    hpc hs hp hmN hy hr hu hx hw hN hlo hhi storage M steps hM hNat
    room.1 room.2.1 room.2.2.1 room.2.2.2.1 room.2.2.2.2 result.pc result.status
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,runFrom_storageInvariant _ A tape s storage _,?_,bounds.2,bounds.1⟩
  · exact (frame.2.2.2 108).trans_le result.flag
  · intro a ha
    rw [frame.2.2.1]
    exact outside a ha

#print axioms split_newton_all_paths_bounded_call
end SchurFormal.LocalSplitVM
