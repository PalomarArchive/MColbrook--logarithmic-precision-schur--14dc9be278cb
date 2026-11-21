module
public import Schur.CellMidpointExact
public import Schur.SubdivisionCellDepth
public section
namespace SchurFormal.SubdivisionValue
open CellSubdivision
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Every active non-scalar parent has an exactly representable midpoint under
the printed grid/depth precision row. Scalar parents make no midpoint call. -/
theorem cellDepth_rounded_midpoints (b H m level : ℕ) (jx jy : Fin (2^m))
    (nodes : List BlockNode) (hb : 2 ≤ b) (hsize : H+m+4 ≤ b) (hH : 1 ≤ H)
    (hlevel : level<2*H) (hpositive : PositiveNodes nodes)
    (hdepth : CellDepth
      (rootCell (8*(2:ℝ)^(-(H:ℤ))*((jx.val:ℝ)/(2:ℝ)^m))
        (8*(2:ℝ)^(-(H:ℤ))*((jy.val:ℝ)/(2:ℝ)^m))) level nodes) :
    ∀node ∈ nodes,node.order≠1 →
      let horizontal := levelHorizontal level
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits b (realValue (roundBits b (lo+hi))/2))=
        node.cell.midpoint horizontal := by
  intro node hn hne
  have hlarge : 1<node.order := by have hp:=hpositive node hn;omega
  obtain ⟨choices,hcell⟩ := hdepth node hn hlarge
  dsimp only
  rw [hcell]
  exact rounded_levelPath_midpoint_exact b H m jx jy choices level hb hsize hH hlevel

end SchurFormal.SubdivisionValue
