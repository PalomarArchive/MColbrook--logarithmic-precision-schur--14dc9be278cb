module
public import Schur.FrameAssemblyValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

/-- Every completed frame ends before the next old block starts. -/
theorem Placed_end_le {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames) :
    ∀frame∈frames,frame.start+frame.oldNode.order≤offset+(frames.map (fun f=>f.oldNode.order)).sum := by
  induction hp with
  | nil offset=>simp
  | @cons offset frame rest hs hr ih=>
    intro next hn
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hn with heq|hmem
    · subst next
      omega
    · have h := ih next hmem
      omega

theorem Placed_snoc {offset : ℕ} {frames : List FrameData} (hp : Placed offset frames)
    (frame : FrameData) (hs : frame.start=offset+(frames.map (fun f=>f.oldNode.order)).sum) :
    Placed offset (frames++[frame]) := by
  induction hp with
  | nil offset=>
    apply Placed.cons
    · simpa using hs
    · exact Placed.nil _
  | @cons offset head rest hhead hrest ih=>
    apply Placed.cons hhead
    apply ih
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using hs

theorem frameEntry_after (frames : List FrameData) (cutoff i j : ℕ)
    (hbefore : ∀frame∈frames,frame.start+frame.oldNode.order ≤ cutoff) (hi : cutoff ≤ i) :
    frameEntry frames i j=0 := by
  induction frames with
  | nil=>rfl
  | cons frame rest ih=>
    have hhead := hbefore frame (by simp)
    have hrow : ¬(frame.start ≤ i ∧ i<frame.start+frame.oldNode.order) := by omega
    rw [frameEntry,dite_eq_right hrow]
    exact ih (fun f hf=>hbefore f (by simp [hf]))

theorem frameEntry_snoc (frames : List FrameData) (frame : FrameData) (i j : ℕ)
    (hbefore : ∀old∈frames,old.start+old.oldNode.order≤frame.start) :
    frameEntry (frames++[frame]) i j=
      if frame.start ≤ i ∧ i<frame.start+frame.oldNode.order then frameEntry [frame] i j
      else frameEntry frames i j := by
  induction frames with
  | nil=>
    by_cases hrow : frame.start ≤ i ∧ i<frame.start+frame.oldNode.order
    · simp only [List.nil_append,ite_eq_left hrow]
    · simp only [List.nil_append,ite_eq_right hrow,frameEntry,dite_eq_right hrow]
  | cons old rest ih=>
    have hhead := hbefore old (by simp)
    have hrest : ∀f∈rest,f.start+f.oldNode.order≤frame.start := fun f hf=>hbefore f (by simp [hf])
    by_cases hold : old.start ≤ i ∧ i<old.start+old.oldNode.order
    · have hnew : ¬(frame.start ≤ i ∧ i<frame.start+frame.oldNode.order) := by omega
      simp only [List.cons_append,frameEntry,dite_eq_left hold,ite_eq_right hnew]
    · simp only [List.cons_append,frameEntry,dite_eq_right hold]
      exact ih hrest

/-- The incremental memory overwrite is exactly the value-level frame assembly. -/
theorem assembleFrames_snoc_entry {n : ℕ} (frames : List FrameData) (frame : FrameData)
    (i j : Fin n) (hbefore : ∀old∈frames,old.start+old.oldNode.order≤frame.start) :
    assembleFrames n (frames++[frame]) i j=
      if h : frame.start ≤ i.val ∧ i.val<frame.start+frame.oldNode.order ∧
          frame.start ≤ j.val ∧ j.val<frame.start+frame.oldNode.order then
        frame.basis ⟨i.val-frame.start,by omega⟩ ⟨j.val-frame.start,by omega⟩
      else assembleFrames n frames i j := by
  change frameEntry (frames++[frame]) i.val j.val=_
  rw [frameEntry_snoc frames frame i.val j.val hbefore]
  by_cases hrow : frame.start ≤ i.val ∧ i.val<frame.start+frame.oldNode.order
  · rw [ite_eq_left hrow]
    rw [frameEntry,dite_eq_left hrow]
    by_cases hcol : frame.start ≤ j.val ∧ j.val<frame.start+frame.oldNode.order
    · have hboth : frame.start ≤ i.val ∧ i.val<frame.start+frame.oldNode.order ∧
          frame.start ≤ j.val ∧ j.val<frame.start+frame.oldNode.order := ⟨hrow.1,hrow.2,hcol.1,hcol.2⟩
      rw [dite_eq_left hcol,dite_eq_left hboth]
    · rw [dite_eq_right hcol,dite_eq_right (by omega)]
      exact (frameEntry_after frames frame.start i.val j.val hbefore hrow.1).symm
  · rw [ite_eq_right hrow,dite_eq_right (by omega)]
    rfl

end SchurFormal.SubdivisionValue
