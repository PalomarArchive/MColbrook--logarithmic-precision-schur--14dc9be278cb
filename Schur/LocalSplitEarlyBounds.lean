module
public import Schur.LocalSplitInitializationBounds
public import Schur.LocalSplitShiftBoundedCall
public import Schur.LocalSplitNewtonPrepareBounds
public import Schur.LocalSplitNewtonBoundedCall
public import Schur.LocalSplitMemoryBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace SchurFormal.CheckedNewtonVM
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_early_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (hb:2≤b) (hm:1≤p.m) (hsmall:(p.m:ℝ)*roundingUnit b≤1/128)
    (hpc:s.pc=0) (h:SplitInputs s b p used) (storage:StorageInvariant s)
    (hsep:p.input+2*p.m*p.m≤p.work)
    (res:SplitNaturalResources p M) (hNat:∀r,s.naturals r≤M) :
    ∃steps≤p.count*(32768*(p.m+1)^3)+31*p.m*p.m+4*p.m+76,
      let t:=runFrom splitProgram A tape s steps
      SplitThresholdContext t b p used ∧ t.pc=2899 ∧ t.naturals 108≤1 ∧
      t.usedBits=s.usedBits ∧ StorageInvariant t ∧
      (∀a,(a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a) ∧
      (∀r,t.naturals r≤M) ∧
      ∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64) := by
  obtain ⟨ci,pi,mi,bi,i3,i4,i5,i6,i0⟩:=split_initialization_return A tape s b p used hpc h
  let i:=runFrom splitProgram A tape s 35
  have ib:=split_initialization_natural_bounds A tape s b p used M hpc h res hNat
  let C:=factorMemoryMatrix p.m i.memory p.input
  let ts:=19*p.m*p.m+4*p.m+7
  let q:=runFrom splitProgram A tape i ts
  have qr:=split_shift_bounded_call A tape i b p C pi ci.status ci.precision i3 i4 i5 i6 i0 rfl hsep
    M res.two ib.1 (by have room:=res.heap;dsimp [envelope] at room;nlinarith)
  have cq:=split_context_call i q b p used ci qr.1
  have stq:StorageInvariant q:=runFrom_storageInvariant _ A tape i (runFrom_storageInvariant _ A tape s storage _) _
  obtain ⟨cp,pp,mp,bp,p96,p97,p98,p99,p100,p101,p102,p32,p33⟩:=
    split_newton_prepare A tape q b p used qr.2.1 cq hb stq
  let d:=runFrom splitProgram A tape q 12
  have qb:=split_newton_prepare_natural_bounds A tape q b p used M qr.2.1 cq res qr.2.2.2.2.1
  have std:StorageInvariant d:=runFrom_storageInvariant _ A tape q stq _
  obtain ⟨tn,htn,fn,npc,nflag,stn,nout,nNat,nThrough⟩:=split_newton_all_paths_bounded_call A tape d b p hb hm hsmall
    pp cp.status cp.precision p96 p97 p98 p99 p100 p101 p102 p32 p33 std M res.two qb.1 res.heap
  let t:=runFrom splitProgram A tape d tn
  have toQ:runFrom splitProgram A tape s (35+ts)=q:=by rw [Operational.runFrom_add]
  have toD:runFrom splitProgram A tape s (35+ts+12)=d:=by rw [Operational.runFrom_add,toQ]
  have execution:runFrom splitProgram A tape s (35+ts+12+tn)=t:=by rw [Operational.runFrom_add,toD]
  have qThrough:=prefix_naturals_append A tape s i 35 ts (M^(2^64)) rfl ib.2
    (fun u hu r=>(qr.2.2.2.2.2 u hu r).trans (Nat.pow_le_pow_right (by have hm:=res.two;omega) (by decide)))
  have dThrough:=prefix_naturals_append A tape s q (35+ts) 12 (M^(2^64)) toQ qThrough qb.2
  refine ⟨35+ts+12+tn,by dsimp [ts];nlinarith,?_⟩
  rw [execution]
  refine ⟨split_threshold_context_call d t b p used cp fn,npc,nflag,
    fn.bits.trans (bp.trans (qr.1.bits.trans bi)),stn,?_,nNat,?_⟩
  · intro a ha
    exact (nout a (newton_memory_outside _ _ _ ha)).trans ((congrFun mp a).trans
      ((qr.2.2.2.1 a (newton_memory_outside _ _ _ ha).1).trans (congrFun mi a)))
  · exact prefix_naturals_append A tape s d (35+ts+12) tn (M^(2^64)) toD dThrough nThrough

#print axioms split_early_natural_bounds
end SchurFormal.LocalSplitVM
