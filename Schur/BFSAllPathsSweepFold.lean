module
public import Schur.BFSParentCosts
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Compose actual parent executions over the immutable old partition. The
concrete parent theorem must supply `head`, including the exceptional branch. -/
theorem all_paths_parent_fold {P:Program} {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (cost:BlockNode→ℕ) (M U:ℕ) (hMU:M≤U)
    (I:List BlockNode→List BlockNode→MachineState P→Prop)
    (Abort:MachineState P→Prop) (Frame:MachineState P→MachineState P→Prop)
    (frameRefl:∀pre rest s,I pre rest s → Frame s s)
    (frameTrans:∀s t u,Frame s t → Frame t u → Frame s u)
    (invariantNative:∀pre rest s,I pre rest s → ∀r,s.naturals r≤M)
    (head:∀pre node rest s,I pre (node::rest) s →
      ∃steps,steps≤cost node ∧
        Frame s (runFrom P A tape s steps) ∧
        (∀r,(runFrom P A tape s steps).naturals r≤M) ∧
        (∀t,t≤steps → ∀r,(runFrom P A tape s t).naturals r≤U) ∧
        (Abort (runFrom P A tape s steps) ∨ I (pre++[node]) rest (runFrom P A tape s steps)))
    (rest pre:List BlockNode) (s:MachineState P) (hI:I pre rest s):
    ∃steps,steps≤(rest.map cost).sum ∧
      Frame s (runFrom P A tape s steps) ∧
      (∀r,(runFrom P A tape s steps).naturals r≤M) ∧
      (∀t,t≤steps → ∀r,(runFrom P A tape s t).naturals r≤U) ∧
      (Abort (runFrom P A tape s steps) ∨ I (pre++rest) [] (runFrom P A tape s steps)):=by
  induction rest generalizing pre s with
  | nil=>
    refine ⟨0,by simp,frameRefl pre [] s hI,invariantNative pre [] s hI,?_,?_⟩
    · intro t ht r
      have ht0:t=0:=by omega
      subst t
      exact (invariantNative pre [] s hI r).trans hMU
    · exact Or.inr (by simpa only [List.append_nil,runFrom] using hI)
  | cons node rest ih=>
    obtain ⟨first,hFirst,firstFrame,firstNat,firstPrefix,outcome⟩:=head pre node rest s hI
    let middle:=runFrom P A tape s first
    rcases outcome with failed|normal
    · refine ⟨first,?_,firstFrame,firstNat,firstPrefix,Or.inl failed⟩
      simpa only [List.map_cons,List.sum_cons] using hFirst.trans (Nat.le_add_right _ _)
    · obtain ⟨later,hLater,lastFrame,lastNat,lastPrefix,lastOutcome⟩:=ih (pre++[node]) middle normal
      have execution:runFrom P A tape s (first+later)=runFrom P A tape middle later:=runFrom_add A tape s first later
      refine ⟨first+later,?_,?_,?_,?_,?_⟩
      · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add hFirst hLater
      · rw [execution]
        exact frameTrans s middle _ firstFrame lastFrame
      · rw [execution]
        exact lastNat
      · exact prefix_naturals_append A tape s middle first later U rfl firstPrefix lastPrefix
      · rw [execution]
        rcases lastOutcome with failed|complete
        · exact Or.inl failed
        · exact Or.inr (by simpa only [List.append_assoc,List.singleton_append] using complete)

end SchurFormal.BFSLevelVM
