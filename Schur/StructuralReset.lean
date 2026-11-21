module
public import Schur.BoundaryScanBounds
public import Schur.CellMidpointProgram
public section
namespace SchurFormal.BoundaryScanVM
set_option backward.isDefEq.respectTransparency false

theorem loopAfter_naturals_reset (s : MachineState boundaryScanProgram)
    (n marker i k M : ℕ) (h : ∀r,s.naturals r ≤ M)
    (hik : i+k ≤ n+1) (hn : n+1 ≤ M) (haddr : marker+n ≤ M) :
    ∀r,(loopAfter s marker i k).naturals r ≤ M := by
  induction k generalizing s i with
  | zero => exact h
  | succ k ih =>
    exact ih (zeroAfter s marker i) (i+1)
      (zeroAfter_naturals s marker i M h (by omega) (by omega)) (by omega)

theorem successAfter_naturals_reset (s : MachineState boundaryScanProgram)
    (marker i M : ℕ) (h : ∀r,s.naturals r ≤ M) (hi : i ≤ M) (haddr : marker+i ≤ M) :
    ∀r,(successAfter s marker i).naturals r ≤ M := by
  intro r
  simp only [successAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem scanAfter_naturals_reset (s : MachineState boundaryScanProgram)
    (n marker start stop M : ℕ) (hM : 2 ≤ M) (h : ∀r,s.naturals r ≤ M)
    (hlo : start < stop) (hhi : stop ≤ n) (hn : n+1 ≤ M) (haddr : marker+n ≤ M) :
    ∀r,(scanAfter s marker start stop).naturals r ≤ M := by
  have hStart := setupAfter_naturals s start M hM h (by omega)
  have hLoop := loopAfter_naturals_reset (setupAfter s start) n marker (start+1)
    (stop-(start+1)) M hStart (by omega) hn haddr
  exact successAfter_naturals_reset _ marker stop M hLoop (by omega) (by omega)
end SchurFormal.BoundaryScanVM

namespace SchurFormal.CellMidpointVM
set_option backward.isDefEq.respectTransparency false

theorem midpointAfter_naturals_reset (s : MachineState midpointProgram) (b M : ℕ)
    (horizontal : Bool) (hM : 1 ≤ M) (h : ∀r,s.naturals r ≤ M) :
    ∀r,(midpointAfter s b horizontal).naturals r ≤ M := by
  intro r
  simp only [midpointAfter,Function.update_apply]
  split_ifs <;> first | exact hM | exact h r
end SchurFormal.CellMidpointVM
