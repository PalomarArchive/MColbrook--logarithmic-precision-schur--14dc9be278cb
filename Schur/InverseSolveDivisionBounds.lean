module
public import Schur.InverseSolveDivisionCall
public import Schur.QRLinkedScalarBounds
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.InverseDivVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem solve_division_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState solveProgram) (b M : ℕ)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b)
    (hM : 1≤M) (hNat : ∀ r,s.naturals r≤M) :
    ∃ steps≤14,
      let out:=runFrom solveProgram A tape s steps
      SolveDivisionFrame s out ∧ out.pc=221 ∧
      (∀ t,t≤steps → ∀ r,(runFrom solveProgram A tape s t).naturals r≤M) ∧
      (∀ r,out.naturals r≤M) := by
  let e:=solveDivisionEmbedding solveFallback
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,ret⟩:=complexDiv_entry_return A tape src b rfl hs hp
  have hf:=kernel_subroutine_call e 21 0 rfl (fun _ h=>h) A tape s steps hpc ⟨ret.1,ret.2.1⟩
  have nn (r : Fin 48) (h4 : 4≤r.val) : ∀ i,e.naturals i≠r := by
    intro i hi
    have hv:=congrArg Fin.val hi
    have hb:=i.isLt
    change 0+i.val=r.val at hv
    change i.val<4 at hb
    omega
  have rr (r : Fin 32) (h16 : 16≤r.val) : ∀ i,e.reals i≠r := by
    intro i hi
    have hv:=congrArg Fin.val hi
    have hb:=i.isLt
    change 0+i.val=r.val at hv
    change i.val<16 at hb
    omega
  have frame : SolveDivisionFrame s (runFrom solveProgram A tape s steps):=
    ⟨hf.2.1,hf.2.2.2.1.trans (ret.2.2.1.trans hp.symm),hf.2.2.2.2.1.trans ret.2.2.2.2.1,
      hf.2.2.1.trans ret.2.2.2.1,
      fun r h4=>hf.2.2.2.2.2.2.2.2 r (nn r h4),
      fun r h16=>hf.2.2.2.2.2.2.2.1 r (rr r h16)⟩
  have bounds:=linked_complex_div_natural_bounds e (fun _ h=>h) A tape s steps M hM hpc ret.2.1 hNat
  exact ⟨steps,hsteps,frame,hf.1,bounds⟩

end SchurFormal.InverseSolveVM
