module
public import Schur.OutputAssemblyInitial
public import Schur.QRLinkedLiteralBounds
public section
namespace SchurFormal.OutputAssemblyVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem output_literal_bound (M:ℕ) (hM:4≤M):NativeLiteralBound outputProgram M:=by
  apply linkedProgram_natural_literal_bound outputShape outputConstants outputFallback outputBlocks M
  · intro pc dst k next hc
    unfold outputFallback at hc
    split at hc <;> cases hc <;> omega
  · intro block hb
    simp only [outputBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · exact FillVM.fill_literal_bound M (by omega)
    · exact StridedFillVM.stridedFill_literal_bound M (by omega)
    · exact CopyVM.copy_literal_bound M (by omega)
    · exact CopyVM.copy_literal_bound M (by omega)

theorem output_initialize_naturals (s:MachineState outputProgram) (n M:ℕ)
    (hn:s.naturals 32=n) (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hsquare:n*n≤M):
    ∀r,(outputInitialize s).naturals r≤M:=by
  intro r
  simp only [outputInitialize,Function.update_apply,hn]
  split_ifs <;> first | exact hNat _ | omega

theorem output_zero_start_naturals (s:MachineState outputProgram) (b n M:ℕ)
    (hn:s.naturals 44=n*n) (hNat:∀r,s.naturals r≤M) (hcount:4*(n*n)≤M):
    ∀r,(outputZeroStart s b).naturals r≤M:=by
  intro r
  simp only [outputZeroStart,Function.update_apply,hn]
  split_ifs <;> first | exact hNat _ | nlinarith

theorem output_diagonal_start_naturals (s:MachineState outputProgram) (b n M:ℕ)
    (hn:s.naturals 32=n) (hNat:∀r,s.naturals r≤M) (hstride:4*(n+1)≤M):
    ∀r,(outputDiagonalStart s b).naturals r≤M:=by
  intro r
  simp only [outputDiagonalStart,Function.update_apply,hn]
  split_ifs <;> first | exact hNat _ | omega

theorem output_copy_start_naturals (s:MachineState outputProgram) (side:Fin 2) (M:ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M):
    ∀r,(outputCopyStart s side).naturals r≤M:=by
  intro r
  simp only [outputCopyStart,Function.update_apply]
  split_ifs <;> first | exact hNat _ | have:=side.isLt;omega

theorem output_control_prefix_naturals {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState outputProgram) (M steps:ℕ) (hsteps:steps≤20)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M):
    ∀t,t≤steps → ∀r,(runFrom outputProgram A tape s t).naturals r≤M^(2^20):=by
  intro t ht r
  exact runFrom_prefix_naturals_bound A tape s M 20 (by omega)
    (output_literal_bound M hM) hNat t (by omega) r

end SchurFormal.OutputAssemblyVM
