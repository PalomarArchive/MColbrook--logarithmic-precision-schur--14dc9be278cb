module
public import Schur.GridOffsetsProgram
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.GridOffsetsVM
open Operational SamplerWordPairVM RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure GridPairReturn {cap:ℕ} (tape:FairBitTape cap)
    (s t:MachineState gridProgram) (start m b:ℕ) : Prop where
  pc:t.pc=49
  status:t.status=.running
  precision:t.precision=some b
  bits:t.usedBits=start+2*m
  memory:t.memory=s.memory
  first:t.naturals 11=readWord tape start m
  second:t.naturals 12=readWord tape (start+m) m
  firstValue:realValue (t.reals 2)=(readWord tape start m:ℝ)/(2:ℝ)^m
  secondValue:realValue (t.reals 3)=(readWord tape (start+m) m:ℝ)/(2:ℝ)^m
  realFrame:∀r,4≤r.val → t.reals r=s.reals r
  naturalFrame:∀r,13≤r.val → t.naturals r=s.naturals r

theorem grid_pair_call {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState gridProgram) (start m b:ℕ)
    (hpc:s.pc=10) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hused:s.usedBits=start) (hcap:start+2*m≤cap)
    (hb:2≤b) (hmb:m≤b) :
    GridPairReturn tape s (runFrom gridProgram A tape s (10*m+29)) start m b:=by
  let e:=gridPairEmbedding
  let u:=projectState e.toRegisterEmbedding 0 s
  have ret:=pair_sample_return A tape u start m b rfl hs hm hused hcap hb hmb hp
  obtain ⟨rpc,rstatus,rbits,rprecision,rmemory,rfirst,rsecond,rvfirst,rvsecond⟩:=ret
  have lift:=kernel_subroutine_call e 39 0
    (pair_code_outside 39 (Or.inr (Or.inr (by decide)))) (fun _ h=>h)
    A tape s (10*m+29) hpc ⟨rpc,rstatus⟩
  refine ⟨lift.1,lift.2.1,lift.2.2.2.1.trans rprecision,
    lift.2.2.2.2.1.trans rbits,lift.2.2.1.trans rmemory,?_,?_,?_,?_,?_,?_⟩
  · exact (lift.2.2.2.2.2.2.1 11).trans rfirst
  · exact (lift.2.2.2.2.2.2.1 12).trans rsecond
  · exact (congrArg realValue (lift.2.2.2.2.2.1 2)).trans rvfirst
  · exact (congrArg realValue (lift.2.2.2.2.2.1 3)).trans rvsecond
  · intro r hr
    apply lift.2.2.2.2.2.2.2.1 r
    intro i he
    have hv:=congrArg Fin.val he
    change 0+i.val=r.val at hv
    have hi:i.val<4:=i.isLt
    omega
  · intro r hr
    apply lift.2.2.2.2.2.2.2.2 r
    intro i he
    have hv:=congrArg Fin.val he
    change 0+i.val=r.val at hv
    have hi:i.val<13:=i.isLt
    omega

end SchurFormal.GridOffsetsVM
