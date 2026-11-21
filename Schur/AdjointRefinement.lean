module
public import Schur.AdjointMemory
public import Schur.AdjointBounds
public section
namespace SchurFormal.AdjointVM
open Operational MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem loop_natural_frame (s : MachineState adjointProgram)
    (b m source target k l : ℕ) (r : Fin 14) (hr:r.val<6) :
    (loopAfter b m source target s k l).naturals r=s.naturals r := by
  induction l generalizing s k with
  | zero=>rfl
  | succ l ih=>
    rw [loopAfter,ih]
    fin_cases r <;> simp_all [entryAfter,Function.update_apply]

theorem adjoint_natural_frame (s : MachineState adjointProgram)
    (b m source target : ℕ) (r : Fin 14) (hr:r.val<6) :
    (adjointAfter s b m source target).naturals r=s.naturals r := by
  change (loopAfter b m source target (initialized s b m) 0 (m*m)).naturals r=_
  rw [loop_natural_frame _ b m source target 0 (m*m) r hr]
  fin_cases r <;> simp_all [initialized,Function.update_apply]

theorem adjoint_entry_matrix {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b source target : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target)
    (hb:2≤b) (hsep:source+2*(m*m)≤target)
    (hfit:∀i j:Fin m,fitsPrecision b (s.memory (address source m i.val j.val+1))) :
    let final:=runFrom adjointProgram A tape s (17*(m*m)+6)
    final.pc=40 ∧ final.status=.running ∧ final.precision=some b ∧ final.usedBits=s.usedBits ∧
    (∀r:Fin 14,r.val<6 → final.naturals r=s.naturals r) ∧
    (∀i j:Fin m,memoryComplex final.memory target m i.val j.val=
      star (memoryComplex s.memory source m j.val i.val)) ∧
    ∀a,a<target∨target+2*(m*m)≤a → final.memory a=s.memory a := by
  dsimp only
  rw [adjoint_entry_return A tape s b m source target hpc hs hp hm hsrc hout]
  have hframe:=adjoint_frame s b m source target
  have hmem:=adjoint_memory s b m source target hsep
  exact ⟨hframe.1,hframe.2.2.2.trans hs,hframe.2.1.trans hp,hframe.2.2.1,
    adjoint_natural_frame s b m source target,
    adjoint_matrix s b m source target hb hsep hfit,hmem.outside⟩

theorem adjoint_cost_bound (m : ℕ) : 17*(m*m)+6≤23*(m+1)^2 := by
  nlinarith

end SchurFormal.AdjointVM
