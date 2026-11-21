module
public import Schur.LocalSplitBitCheckpoints
public import Schur.LocalSplitReservationRejectedBits
public import Schur.LocalSplitRequestPrefix
public import Schur.LocalSplitAllPathsFrame
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

theorem split_rank_bit_checkpoint {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r : ℕ)
    (hpc : s.pc=122) (h : SplitThresholdContext s b p used) (hRank : s.naturals 132=r) :
    SplitBitCheckpoint A tape s := by
  by_cases trivial:r=0 ∨r=p.m
  · obtain ⟨T,_,pc,status,_,bits,_⟩:=split_trivial_rank_return A tape s b p used r hpc h hRank trivial
    exact ⟨T,status,bits,Or.inl pc⟩
  · have nonzero:r≠0:=by omega
    have nonfull:r≠p.m:=by omega
    let v:MachineState splitProgram:={s with pc:=130}
    have entered:=split_nontrivial_rank_steps A tape s b p used r hpc h hRank nonzero nonfull
    have vFrame:SplitCallFrame s v:=⟨h.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
    have cv:=split_threshold_context_call s v b p used h vFrame
    let d:=runFrom splitProgram A tape v 12
    obtain ⟨cd,dpc,_,dbits,_,_,_,dcount,_,du,dcap,rows,cols,rank,_,_,_⟩:=
      split_sampler_prepare A tape v b p used r rfl cv hRank
    have fromD:SplitBitCheckpoint A tape d:=by
      by_cases fit:used+p.m*r≤p.cap
      · obtain ⟨ctx,pc,bits,_,_,_,_,_,_⟩:=split_sampler_descriptor_return A tape d b p used r
          dpc cd dcount du dcap rows cols rank fit
        exact ⟨7,ctx.status,bits,Or.inr pc⟩
      · have reject:d.naturals 9<d.naturals 8+d.naturals 6:=by rw [dcap,du,dcount];omega
        obtain ⟨frame,pc,bits,flag⟩:=split_reservation_rejected_no_bits A tape d dpc cd.status reject
        let f:=runFrom splitProgram A tape d 8
        change f.naturals 15=1 at flag
        have cf:=split_threshold_context_register_call d f b p used cd frame
        have failed:=split_guard_rejected_steps A tape f .sampler pc cf.status cf.zero (by change f.naturals 15≠0;omega)
        have fromF:SplitBitCheckpoint A tape f:=by
          refine ⟨3,?_⟩
          dsimp only
          rw [failed]
          exact ⟨cf.status,rfl,Or.inl rfl⟩
        exact SplitBitCheckpoint.prepend A tape d 8 fromF bits
    have fromV:=SplitBitCheckpoint.prepend A tape v 12 fromD dbits
    have fromS:SplitBitCheckpoint A tape (runFrom splitProgram A tape s 2):=by
      rw [entered];exact fromV
    exact SplitBitCheckpoint.prepend A tape s 2 fromS (by rw [entered])

#print axioms split_rank_bit_checkpoint
end SchurFormal.LocalSplitVM.RequestFlow
