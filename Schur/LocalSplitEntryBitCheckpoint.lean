module
public import Schur.LocalSplitRankBitCheckpoint
public import Schur.LocalSplitAllPathsNewton
public import Schur.LocalSplitAllPathsRank
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational SchurFormal.QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

theorem split_entry_bit_checkpoint {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hdecode : 2*p.m+1<2^b) (hpc : s.pc=0) (h : SplitInputs s b p used)
    (storage : StorageInvariant s) (hsep : p.input+2*p.m*p.m≤p.work) :
    SplitBitCheckpoint A tape s := by
  let C:=factorMemoryMatrix p.m s.memory p.input
  obtain ⟨cn,_,cv,pc,_,bits,stored,_⟩:=split_newton_stage_all_paths A tape s b p used C
    hb hm hsmall hpc h storage rfl hsep
  let v:=runFrom splitProgram A tape s cn
  have fromV:SplitBitCheckpoint A tape v:=by
    by_cases accepted:v.naturals 108=0
    · obtain ⟨cp,_,result⟩:=projector_rank_all_paths A tape v b p used cv hb hdecode pc accepted stored
      let q:=runFrom splitProgram A tape v cp
      rcases result with ⟨terminal,_⟩|ready
      · exact ⟨cp,terminal.inputs.status,terminal.bits,Or.inl terminal.pc⟩
      · have fromQ:=split_rank_bit_checkpoint A tape q b p used (q.naturals 132) ready.pc ready.context rfl
        exact SplitBitCheckpoint.prepend A tape v cp fromQ ready.bits
    · have rejected:=split_guard_rejected_steps A tape v .newton pc cv.status cv.zero accepted
      refine ⟨3,?_⟩
      dsimp only
      rw [rejected]
      exact ⟨cv.status,rfl,Or.inl rfl⟩
  exact SplitBitCheckpoint.prepend A tape s cn fromV bits

theorem split_descriptor_bits {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hb : 2≤b) (hm : 1≤p.m) (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hdecode : 2*p.m+1<2^b) (hpc : s.pc=0) (h : SplitInputs s b p used)
    (storage : StorageInvariant s) (hsep : p.input+2*p.m*p.m≤p.work)
    (time : ℕ) (descriptor : (runFrom splitProgram A tape s time).pc=3219)
    (running : (runFrom splitProgram A tape s time).status=.running) :
    (runFrom splitProgram A tape s time).usedBits=s.usedBits :=
  SplitBitCheckpoint.descriptor_bits A tape s
    (split_entry_bit_checkpoint A tape s b p used hb hm hsmall hdecode hpc h storage hsep)
    time descriptor running

#print axioms split_entry_bit_checkpoint
#print axioms split_descriptor_bits
end SchurFormal.LocalSplitVM.RequestFlow
