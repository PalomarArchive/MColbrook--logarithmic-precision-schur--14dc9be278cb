module
public import Schur.SubdivisionStructure
public import Schur.LeftLevelUpdate
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem guardedMatrix_some_value {m : ℕ} (R : ℝ)
    (A Y : Matrix (Fin m) (Fin m) ℂ) (h : guardedMatrix R A=some Y) : Y=A := by
  unfold guardedMatrix at h
  split_ifs at h
  · exact (Option.some.inj h).symm

theorem levelValue_some_output {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (s next : State n) (work : List FrameData×ℕ×ℕ)
    (hw : processBlocks tape p horizontal s.S s.nodes 0 s.usedBits s.usedEntries=some work)
    (h : levelValue tape p horizontal s=some next) :
    next.S=maskedValue (work.1.flatMap FrameData.children)
        (LevelUpdate.roundedSimilarityLeft p.b (assembleFrames n work.1) s.S) ∧
      next.Q=roundedMatrixMul p.b s.Q (assembleFrames n work.1) ∧
      next.nodes=work.1.flatMap FrameData.children ∧
      next.usedBits=work.2.1 ∧ next.usedEntries=work.2.2 := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  obtain ⟨work',hwork,Y,hY,Q,hQ,left,hLeft,raw,hRaw,hOut⟩ := h
  have heq : work'=work := Option.some.inj (hwork.symm.trans hw)
  subst work'
  have heY := guardedMatrix_some_value p.magnitude _ Y hY
  subst Y
  have heQ := guardedMatrix_some_value p.magnitude _ Q hQ
  subst Q
  have heLeft := guardedMatrix_some_value p.magnitude _ left hLeft
  subst left
  have heRaw := guardedMatrix_some_value p.magnitude _ raw hRaw
  subst raw
  subst next
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end SchurFormal.SubdivisionValue
