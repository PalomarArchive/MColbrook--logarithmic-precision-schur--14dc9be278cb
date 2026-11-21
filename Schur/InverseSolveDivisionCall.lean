module
public import Schur.InverseSolveControl
public section
namespace SchurFormal.InverseSolveVM
open SchurFormal.Operational SchurFormal.InverseDivVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def solveDivisionResult (s : MachineState solveProgram) : Option ℂ :=
  if s.naturals 3=0 then some ⟨realValue (s.reals 13),realValue (s.reals 14)⟩ else none

structure SolveDivisionFrame (initial current : MachineState solveProgram) : Prop where
  status : current.status=.running
  precision : current.precision=initial.precision
  bits : current.usedBits=initial.usedBits
  memory : current.memory=initial.memory
  naturals : ∀ r,4≤r.val → current.naturals r=initial.naturals r
  reals : ∀ r,16≤r.val → current.reals r=initial.reals r

theorem solve_division_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState solveProgram) (b : ℕ)
    (hpc : s.pc=200) (hs : s.status=.running) (hp : s.precision=some b) :
    ∃ steps≤14,
      let t := runFrom solveProgram A tape s steps
      SolveDivisionFrame s t ∧ t.pc=221 ∧
        solveDivisionResult t=
          if qrRoundedAbsSq b (⟨realValue (s.reals 2),realValue (s.reals 3)⟩ : ℂ)=0 then none
          else some (inverseComplexDiv b (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)
            (⟨realValue (s.reals 2),realValue (s.reals 3)⟩ : ℂ)) := by
  let e := solveDivisionEmbedding solveFallback
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hb,hr⟩ := complexDiv_entry_return A tape u b rfl hs hp
  let src := runFrom complexDivProgram A tape u steps
  let dst := runFrom solveProgram A tape s steps
  have hf := kernel_subroutine_call e 21 0 rfl (fun _ h => h)
    A tape s steps hpc ⟨hr.1,hr.2.1⟩
  have nn (r : Fin 48) (h4 : 4≤r.val) : ∀ i,e.naturals i≠r := by
    intro i he
    have hi := i.isLt
    have hv := congrArg Fin.val he
    change 0+i.val=r.val at hv
    change i.val<4 at hi
    omega
  have rr (r : Fin 32) (h16 : 16≤r.val) : ∀ i,e.reals i≠r := by
    intro i he
    have hi := i.isLt
    have hv := congrArg Fin.val he
    change 0+i.val=r.val at hv
    change i.val<16 at hi
    omega
  have frame : SolveDivisionFrame s dst :=
    ⟨hf.2.1,hf.2.2.2.1.trans (hr.2.2.1.trans hp.symm),
      hf.2.2.2.2.1.trans hr.2.2.2.2.1,hf.2.2.1.trans hr.2.2.2.1,
      fun r h4 => hf.2.2.2.2.2.2.2.2 r (nn r h4),
      fun r h16 => hf.2.2.2.2.2.2.2.1 r (rr r h16)⟩
  have value : solveDivisionResult dst=complexDivResult src := by
    have n3 : dst.naturals (e.naturals 3)=src.naturals 3 := hf.2.2.2.2.2.2.1 3
    have r13 : dst.reals (e.reals 13)=src.reals 13 := hf.2.2.2.2.2.1 13
    have r14 : dst.reals (e.reals 14)=src.reals 14 := hf.2.2.2.2.2.1 14
    change (if dst.naturals (e.naturals 3)=0 then
      some (⟨realValue (dst.reals (e.reals 13)),realValue (dst.reals (e.reals 14))⟩ : ℂ)
      else none)=_
    rw [n3,r13,r14]
    rfl
  exact ⟨steps,hb,frame,hf.1,value.trans hr.2.2.2.2.2.1⟩

theorem solve_division_context (s t : MachineState solveProgram)
    (b width rbase ubase xbase : ℕ) (h : SolveContext s b width rbase ubase xbase)
    (hf : SolveDivisionFrame s t) : SolveContext t b width rbase ubase xbase :=
  ⟨hf.status,hf.precision.trans h.precision,
    (hf.naturals 32 (by decide)).trans h.order,
    (hf.naturals 33 (by decide)).trans h.rBase,
    (hf.naturals 34 (by decide)).trans h.uBase,
    (hf.naturals 35 (by decide)).trans h.xBase,
    (hf.naturals 40 (by decide)).trans h.zero,
    (hf.naturals 41 (by decide)).trans h.one,
    (hf.naturals 42 (by decide)).trans h.two,
    (hf.naturals 47 (by decide)).trans h.flag⟩

end SchurFormal.InverseSolveVM
