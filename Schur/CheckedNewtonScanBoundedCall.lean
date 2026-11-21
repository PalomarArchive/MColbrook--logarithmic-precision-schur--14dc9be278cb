module
public import Schur.CheckedNewtonCalls
public import Schur.LinkedComponentBounds
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational SchurFormal.MultiplyVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
theorem scan_call_bounded (e : SubroutineEmbedding MagnitudeScanVM.scanProgram newtonProgram)
    (hactive : ∀pc,pc ≠ 12 → e.active pc)
    (hLowR : ∀i,(e.reals i).val < 32) (hLowN : ∀i,(e.naturals i).val < 96)
    {n cap m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState newtonProgram) (base : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running)
    (hc : s.naturals (e.naturals 3)=2*m*m) (hb : s.naturals (e.naturals 4)=base)
    (hlo : realValue (s.reals (e.reals 0))=-(R^100/4))
    (hhi : realValue (s.reals (e.reals 1))=R^100/4)
    (hmem : ∀i j,memoryComplex s.memory base m i.val j.val=C i j)
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) (hcap : base+2*m*m+1≤M) :
    ∃steps,steps ≤ 12*m*m+5 ∧
      NewtonCallFrame s (runFrom newtonProgram A tape s steps) ∧
      (runFrom newtonProgram A tape s steps).pc=e.labels 12 ∧
      (runFrom newtonProgram A tape s steps).naturals (e.naturals 9)=
        (if matrixMagnitudeSafe R C then 0 else 1) ∧
      (runFrom newtonProgram A tape s steps).memory=s.memory ∧
      (∀r,(runFrom newtonProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom newtonProgram A tape s u).naturals r≤M) := by
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,hret,hstatus,hflag,hm,hp,hbits,ha⟩ := MagnitudeScanVM.scan_matrix_return
    A tape u base R C rfl hs hc hb hlo hhi hmem
  have hcall := call_frame e hLowR hLowN 12 0 rfl hactive A tape s steps hpc
    ⟨hret,hstatus,hp,hbits⟩
  have bounds:=linked_magnitude_scan_natural_bounds e hactive A tape s (2*m*m) base steps M
    hpc hs hc hb hstatus hNat hcap
  exact ⟨steps,hsteps,hcall.1,hcall.2.1,(hcall.2.2.2 9).trans hflag,hcall.2.2.1.trans hm,bounds.2,bounds.1⟩

#print axioms scan_call_bounded
end SchurFormal.CheckedNewtonVM
