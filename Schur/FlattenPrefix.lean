module
public import Schur.SubdivisionAlgorithm
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem flatMap_prefix_decomposition (frames : List FrameData)
    (pre post : List BlockNode) (node : BlockNode)
    (h : frames.flatMap FrameData.children=pre++node::post) :
    ∃ before : List FrameData,∃ frame : FrameData,∃ after : List FrameData,
    ∃ localPre localPost : List BlockNode,
      frames=before++frame::after ∧ frame.children=localPre++node::localPost ∧
      pre=before.flatMap FrameData.children++localPre ∧
      post=localPost++after.flatMap FrameData.children := by
  induction frames generalizing pre post with
  | nil =>
    have hh := congrArg List.length h
    simp only [List.flatMap_nil,List.length_nil,List.length_append,List.length_cons] at hh
    omega
  | cons first rest ih =>
    change first.children++rest.flatMap FrameData.children=pre++node::post at h
    rcases List.append_eq_append_iff.mp h with ⟨extra,hpre,htail⟩|⟨extra,hhead,hrest⟩
    · obtain ⟨before,frame,after,localPre,localPost,hframes,hchildren,hprefix,hpost⟩ :=
        ih extra post htail
      refine ⟨first::before,frame,after,localPre,localPost,?_,hchildren,?_,hpost⟩
      · rw [hframes]
        rfl
      · rw [hpre,hprefix]
        simp only [List.flatMap_cons,List.append_assoc]
    · cases extra with
      | nil =>
        have htail : rest.flatMap FrameData.children=[]++node::post := by
          simpa only [List.nil_append] using hrest.symm
        obtain ⟨before,frame,after,localPre,localPost,hframes,hchildren,hprefix,hpost⟩ :=
          ih [] post htail
        refine ⟨first::before,frame,after,localPre,localPost,?_,hchildren,?_,hpost⟩
        · rw [hframes]
          rfl
        · have hp : pre=first.children := by simpa only [List.append_nil] using hhead.symm
          rw [hp]
          simp only [List.flatMap_cons,List.append_assoc]
          rw [← hprefix]
          simp
      | cons next extra =>
        simp only [List.cons_append] at hrest
        obtain ⟨hn,hpost⟩ := List.cons.inj hrest
        subst next
        exact ⟨[],first,rest,pre,extra,rfl,hhead,rfl,hpost⟩
end SchurFormal.SubdivisionValue
