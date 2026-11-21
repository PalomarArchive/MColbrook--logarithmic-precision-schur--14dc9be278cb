module
public import Schur.BFSLevelPhases
public import Schur.CellStorage
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue CellSubdivision CellStorage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Endpoint loads read exactly the physical cell. Thus the proved dyadic
midpoint identity applies to the numerical cut actually passed to LocalSplit. -/
theorem cells_midpoint_exact (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (b : ℕ) (horizontal : Bool) (cell : Cell)
    (hCell : storedCell s.memory (s.naturals 13) (s.naturals 3)=cell)
    (hRound :
      let lo := if horizontal then cell.lowerY else cell.lowerX
      let hi := if horizontal then cell.upperY else cell.upperX
      realValue (roundBits b (realValue (roundBits b (lo+hi))/2))=cell.midpoint horizontal) :
    realValue ((CellMidpointVM.midpointAfter
      (projectState (midpointEmbedding k).toRegisterEmbedding 0 (cellLoadAfter k s))
        b horizontal).reals 5)=cell.midpoint horizontal := by
  have hx0 : realValue ((cellLoadAfter k s).reals 0)=cell.lowerX := by
    have hLoad : (cellLoadAfter k s).reals 0=s.memory (s.naturals 13+4*s.naturals 3) := by
      simp [cellLoadAfter,Function.update_apply,Fin.ext_iff] <;> congr 1 <;> omega
    rw [hLoad]
    exact congrArg Cell.lowerX hCell
  have hx1 : realValue ((cellLoadAfter k s).reals 1)=cell.upperX := by
    have hLoad : (cellLoadAfter k s).reals 1=s.memory (s.naturals 13+4*s.naturals 3+1) := by
      simp [cellLoadAfter,Function.update_apply,Fin.ext_iff] <;> congr 1 <;> omega
    rw [hLoad]
    exact congrArg Cell.upperX hCell
  have hy0 : realValue ((cellLoadAfter k s).reals 2)=cell.lowerY := by
    have hLoad : (cellLoadAfter k s).reals 2=s.memory (s.naturals 13+4*s.naturals 3+2) := by
      simp [cellLoadAfter,Function.update_apply,Fin.ext_iff] <;> congr 1 <;> omega
    rw [hLoad]
    exact congrArg Cell.lowerY hCell
  have hy1 : realValue ((cellLoadAfter k s).reals 3)=cell.upperY := by
    have hLoad : (cellLoadAfter k s).reals 3=s.memory (s.naturals 13+4*s.naturals 3+3) := by
      simp [cellLoadAfter,Function.update_apply,Fin.ext_iff] <;> congr 1 <;> omega
    rw [hLoad]
    exact congrArg Cell.upperY hCell
  cases horizontal
  · change realValue (roundBits b
      (realValue (roundBits b (realValue ((cellLoadAfter k s).reals 0)+
        realValue ((cellLoadAfter k s).reals 1)))/2))=cell.midpoint false
    rw [hx0,hx1]
    exact hRound
  · change realValue (roundBits b
      (realValue (roundBits b (realValue ((cellLoadAfter k s).reals 2)+
        realValue ((cellLoadAfter k s).reals 3)))/2))=cell.midpoint true
    rw [hy0,hy1]
    exact hRound

end SchurFormal.BFSLevelVM
