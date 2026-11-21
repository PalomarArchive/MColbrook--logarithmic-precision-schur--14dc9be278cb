module
public import Schur.LocalSplitRandomFrame
public import Schur.SamplerMatrixControl
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem split_reservation_rejected_no_bits {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (hpc : s.pc=3200) (hs : s.status=.running)
    (rejected : s.naturals 9<s.naturals 8+s.naturals 6) :
    let t:=runFrom splitProgram A tape s 8
    SplitRegisterFrame s t ∧ t.pc=3649 ∧ t.usedBits=s.usedBits ∧t.naturals 15=1 := by
  let e:=samplerEmbedding
  let src:=projectState e.toRegisterEmbedding 0 s
  have initialized:=SamplerMatrixVM.initialize_steps A tape src rfl hs
  have guard:=SamplerMatrixVM.guard_rejected_steps A tape (SamplerMatrixVM.initialized src) rfl hs
    (by change src.naturals 9<src.naturals 8+src.naturals 6;exact rejected)
  have source:runFrom SamplerMatrixVM.matrixProgram A tape src 8=
      SamplerMatrixVM.rejected (SamplerMatrixVM.initialized src):=by
    change runFrom SamplerMatrixVM.matrixProgram A tape src (6+2)=_
    rw [runFrom_add,initialized,guard]
  have lowR:∀i,(e.reals i).val<64:=by
    intro i;rw [sampler_embedding_reals];have hi:i.val<32:=i.isLt;omega
  have lowN:∀i,(e.naturals i).val<128:=by
    intro i;rw [sampler_embedding_naturals];have hi:i.val<64:=i.isLt;omega
  have finish:(runFrom SamplerMatrixVM.matrixProgram A tape src 8).pc=449 ∧
      (runFrom SamplerMatrixVM.matrixProgram A tape src 8).status=.running ∧
      (runFrom SamplerMatrixVM.matrixProgram A tape src 8).precision=src.precision:=by
    rw [source];exact ⟨rfl,hs,rfl⟩
  obtain ⟨frame,pc,_,bits,naturals⟩:=split_random_call_frame e lowR lowN 449 0
    SamplerMatrixVM.matrix_program_return (fun _ h=>h) A tape s 8 hpc finish
  dsimp only
  refine ⟨frame,pc,?_,?_⟩
  · rw [bits,source];rfl
  · have value:=naturals 15
    rw [source] at value
    exact value.trans (by simp [SamplerMatrixVM.rejected])

#print axioms split_reservation_rejected_no_bits
end SchurFormal.LocalSplitVM
