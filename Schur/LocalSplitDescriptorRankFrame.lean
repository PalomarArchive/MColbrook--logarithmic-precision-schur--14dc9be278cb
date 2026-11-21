module
public import Schur.LocalSplitDescriptorRegisterFrame
public section
namespace SchurFormal.LocalSplitVM.RequestFlow
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

theorem split_post_no_rank_write (pc : Fin 6000) (hpc : PostRequestLabel pc) :
    ¬writesNatural (splitProgram.code pc) 132 := by
  apply linkedCode_no_natural_write_at (shape:=splitShape) splitFallback splitBlocks 132 pc
  · unfold splitFallback
    split <;>simp_all [writesNatural,PostRequestLabel] <;>omega
  · intro block hb i heq
    have low:=split_blocks_natural_low block hb i
    have value:=congrArg Fin.val heq
    change (block.naturals i).val=132 at value
    omega

theorem split_rank_after_descriptor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (descriptor : s.pc=3219) (status : s.status=.running)
    (steps : ℕ) : (runFrom splitProgram A tape s steps).naturals 132=s.naturals 132 := by
  cases steps with
  | zero=>rfl
  | succ steps=>
    let next:MachineState splitProgram:={s with pc:=3207}
    have first:runFrom splitProgram A tape s 1=next:=by
      apply MultiplyVM.state_ext
      all_goals simp [runFrom,transition,descriptor,status,split_descriptor_code,next]
    have entered:PostRequestLabel next.pc:=by norm_num [next,PostRequestLabel]
    have rankFrame:(runFrom splitProgram A tape next steps).naturals 132=next.naturals 132:=by
      apply runFrom_natural_frame A tape next 132 steps
      intro i _
      exact split_post_no_rank_write _ (split_after_request_pc_safe A tape next entered i)
    rw [show steps+1=1+steps by omega,runFrom_add,first]
    exact rankFrame

theorem split_rank_between_descriptor_and_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState splitProgram) (i finish : ℕ) (hi : i≤finish)
    (descriptor : (runFrom splitProgram A tape s i).pc=3219)
    (status : (runFrom splitProgram A tape s i).status=.running) :
    (runFrom splitProgram A tape s finish).naturals 132=(runFrom splitProgram A tape s i).naturals 132 := by
  have preserved:=split_rank_after_descriptor A tape (runFrom splitProgram A tape s i) descriptor status (finish-i)
  rw [←runFrom_add,show i+(finish-i)=finish by omega] at preserved
  exact preserved

#print axioms split_post_no_rank_write
#print axioms split_rank_after_descriptor
#print axioms split_rank_between_descriptor_and_return
end SchurFormal.LocalSplitVM.RequestFlow
