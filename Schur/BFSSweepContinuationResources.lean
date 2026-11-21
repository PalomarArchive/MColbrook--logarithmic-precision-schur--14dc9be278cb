module
public import Schur.BFSSweepNaturalResources
public import Schur.BFSSweepControlFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem sweep_continuation_resources (k : LocalSplitKernel)
    (s : MachineState (levelProgram k)) (p : Controls) (d : SweepData)
    (horizontal : Bool) (ctx : SweepContext k s p d horizontal)
    (M : ℕ) (res : SweepNaturalResources p d M)
    (bound : s.naturals 3+s.naturals 5≤d.n) (count : s.naturals 8≤d.n) :
    s.naturals 3+s.naturals 5≤s.naturals 0 ∧
    s.naturals 10+2*s.naturals 0*(s.naturals 3+s.naturals 5)≤M ∧
    s.naturals 13+4*(s.naturals 3+s.naturals 5)+4≤M ∧
    s.naturals 11+s.naturals 3+s.naturals 5≤M ∧ s.naturals 8+1≤M ∧
    2*s.naturals 5*s.naturals 5≤M ∧ 2*(s.naturals 5+1)≤M ∧
    s.naturals 15+(s.naturals 5+1)*2*s.naturals 5≤M := by
  have m:s.naturals 5≤d.n:=by omega
  obtain ⟨square,stride,localEnd⟩:=SweepNaturalResources.identity_room p d M (s.naturals 5) res m
  have frame:=res.suffix.buffers .frame
  have cells:=res.cells
  have markers:=res.suffix.markers
  have mul:=Nat.mul_le_mul_left (2*d.n) bound
  refine ⟨by rw [ctx.order];exact bound,?_,?_,?_,?_,square,stride,?_⟩
  · rw [ctx.frame,ctx.order]
    change d.frame+2*d.n*d.n+1≤M at frame
    omega
  · rw [ctx.cells];omega
  · rw [ctx.markers];omega
  · omega
  · rw [ctx.localBasis];exact localEnd

#print axioms sweep_continuation_resources
end SchurFormal.BFSLevelVM
