module
public import Schur.MainConstantPrepCall
public import Schur.SubroutineLiteralBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_constant_prep_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b J M:ℕ) (hb:2≤b) (hJ:32≤J)
    (hpc:s.pc=mainEmbedding_4.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hterms:s.naturals (mainN 21)=J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hM:256≤M) (hNat:∀r,s.naturals r≤M) (hbudget:2*J+2≤M)
    (hLiteral:NativeLiteralBound mainProgram M)
    (hLogLiteral:NativeLiteralBound SamplerLogVM.logProgram M)
    (hAtanLiteral:NativeLiteralBound SamplerAtanVM.atanProgram M):
    (∀r,(runFrom mainProgram A tape s (33*J+61)).naturals r≤M) ∧
      ∀t,t≤33*J+61 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^11):=by
  let src:=projectState mainEmbedding_4.toRegisterEmbedding 0 s
  have sourceLiteral:=subroutine_source_literal_bound mainEmbedding_4 410 0
    (SamplerEntryVM.entry_control_code _ 410 (by decide)) (fun _ h=>h) M hLiteral
  have value:=SamplerEntryVM.constant_prep_evaluate A tape src b J hb hJ rfl hs hp hterms hscaled
  have bounds:=SamplerEntryVM.constant_prep_natural_bounds A tape src b J M hb hJ
    rfl hs hp hterms hscaled hM (fun i=>hNat (mainEmbedding_4.naturals i))
    hbudget sourceLiteral hLogLiteral hAtanLiteral
  constructor
  · exact subroutine_return_naturals_bound mainEmbedding_4 410 0
      (SamplerEntryVM.entry_control_code _ 410 (by decide)) (fun _ h=>h)
      A tape s (33*J+61) M hpc value.2.1 hNat bounds.1
  · exact subroutine_prefix_naturals_bound mainEmbedding_4 410 0
      (SamplerEntryVM.entry_control_code _ 410 (by decide)) (fun _ h=>h)
      A tape s (33*J+61) (M^(2^11)) hpc value.2.1
      (fun i=>(hNat i).trans (Nat.le_self_pow (by decide) M)) bounds.2

end SchurFormal.MainVM
