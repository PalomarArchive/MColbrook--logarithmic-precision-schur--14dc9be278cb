module
public import Schur.MainProgramBasic
public import Schur.NativePowerTwoBounds
public import Schur.QRSubroutineCall
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.MainVM
open Operational PowerTwoVM NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

structure MainPowerFrame (s t:MachineState mainProgram):Prop where
  status:t.status=.running
  precision:t.precision=s.precision
  bits:t.usedBits=s.usedBits
  memory:t.memory=s.memory
  reals:t.reals=s.reals
  naturals:∀r,8≤r.val → t.naturals r=s.naturals r

theorem main_power_call
    (e:SubroutineEmbedding powerProgram mainProgram) (hactive:∀pc,pc≠7 → e.active pc)
    (hn:∀i,(e.naturals i).val=i.val)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (width:ℕ) (hpc:s.pc=e.labels 0)
    (hs:s.status=.running) (hw:s.naturals (e.naturals 3)=width):
    let out:=runFrom mainProgram A tape s (3*width+5)
    MainPowerFrame s out ∧ out.pc=e.labels 7 ∧ out.naturals (e.naturals 5)=2^width:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have value:=power_evaluate_entry A tape src width rfl hs hw
  have frame:=power_entry_frame A tape src width rfl hs hw
  have hf:=kernel_subroutine_call e 7 5 rfl hactive A tape s (3*width+5) hpc ⟨value.1,value.2.1⟩
  refine ⟨⟨hf.2.1,hf.2.2.2.1.trans frame.2.1,hf.2.2.2.2.1.trans frame.2.2.2.1,
    hf.2.2.1.trans frame.2.2.1,?_,?_⟩,hf.1,?_⟩
  · funext r
    apply hf.2.2.2.2.2.2.2.1
    intro i
    exact Fin.elim0 i
  · intro r hr
    apply hf.2.2.2.2.2.2.2.2
    intro i hi
    have hv:=congrArg Fin.val hi
    rw [hn] at hv
    have hi':i.val<8:=i.isLt
    omega
  · exact (hf.2.2.2.2.2.2.1 5).trans value.2.2

theorem main_power_natural_bounds
    (e:SubroutineEmbedding powerProgram mainProgram) (hactive:∀pc,pc≠7 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (width M:ℕ) (hpc:s.pc=e.labels 0)
    (hs:s.status=.running) (hw:s.naturals (e.naturals 3)=width)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^width≤M):
    ∀t,t≤3*width+5 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have value:=power_evaluate_entry A tape src width rfl hs hw
  apply subroutine_prefix_naturals_bound e 7 5 rfl hactive A tape s (3*width+5) M hpc value.2.1 hNat
  intro t ht r
  exact power_entry_prefix_nat_bound A tape src width M t rfl hs hw
    (fun j=>hNat (e.naturals j)) hM (by rw [←hw];exact hNat _) hpow ht r

end SchurFormal.MainVM
