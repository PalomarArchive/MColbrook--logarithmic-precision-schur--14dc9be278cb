module

public import Schur.QRDotExecution
public import Schur.HouseholderApply

public section
namespace SchurFormal.QRDotVM
open SchurFormal.Operational SchurFormal.MultiplyVM
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem ofFn_finRev {alpha : Type*} (m : ℕ) (f : Fin m → alpha) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp
    apply congrArg f
    apply Fin.ext
    change m-(i+1) = m-1-i
    omega

theorem dot_reversed_buffers {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b m a c : ℕ)
    (w y : EuclideanSpace ℂ (Fin m))
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 0 = m) (ha : s.naturals 3 = a) (hc : s.naturals 4 = c)
    (hleft : ∀ i : Fin m, memoryComplex s.memory a m 0 i.val = conj (w i.rev))
    (hright : ∀ i : Fin m, memoryComplex s.memory c m i.val 0 = y i.rev) :
    (⟨realValue ((runFrom dotProgram A tape s (24*m+9)).reals 10),
      realValue ((runFrom dotProgram A tape s (24*m+9)).reals 11)⟩ : ℂ) =
      qrRoundedInner b w y := by
  have he := dot_evaluate_entry A tape s b m a c hpc hs hp hm ha hc
  rw [he.2.2.2.2.2]
  have hlist : List.ofFn (fun i : Fin m =>
      (memoryComplex s.memory a m 0 i.val, memoryComplex s.memory c m i.val 0)) =
      (List.ofFn (fun i : Fin m => (conj (w i), y i))).reverse := by
    calc
      _ = List.ofFn (fun i : Fin m => (conj (w i.rev), y i.rev)) := by
        apply congrArg (fun f : Fin m → ℂ × ℂ => List.ofFn f)
        funext i
        rw [hleft i, hright i]
      _ = _ := ofFn_finRev m (fun i : Fin m => (conj (w i), y i))
  rw [hlist]
  rfl

theorem dot_actual_inner_error {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState dotProgram) (b m a c : ℕ) (hb : 2 ≤ b)
    (w y : EuclideanSpace ℂ (Fin m))
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 0 = m) (ha : s.naturals 3 = a) (hc : s.naturals 4 = c)
    (hleft : ∀ i : Fin m, memoryComplex s.memory a m 0 i.val = conj (w i.rev))
    (hright : ∀ i : Fin m, memoryComplex s.memory c m i.val 0 = y i.rev)
    (hsmall : (m : ℝ)*roundingUnit b ≤ 1/4) :
    ‖(⟨realValue ((runFrom dotProgram A tape s (24*m+9)).reals 10),
      realValue ((runFrom dotProgram A tape s (24*m+9)).reals 11)⟩ : ℂ) -
      inner ℂ w y‖ ≤ 16*(m : ℝ)*roundingUnit b*‖w‖*‖y‖ := by
  rw [dot_reversed_buffers A tape s b m a c w y hpc hs hp hm ha hc hleft hright]
  exact qrRoundedInner_error b hb w y hsmall

end SchurFormal.QRDotVM
