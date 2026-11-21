module
public import Schur.DescriptorTrace
public import Schur.SubdivisionAlgorithm
public section
namespace SchurFormal.Operational
open SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem trace_potential_parent_fold {P:Program} {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (charge:MachineState P→ℕ) (fit:MachineState P→Prop)
    (used:MachineState P→ℕ) (budget:ℕ) (cost:BlockNode→ℕ)
    (I:List BlockNode→List BlockNode→MachineState P→Prop) (Abort:MachineState P→Prop)
    (bounded:∀pre rest s,I pre rest s → used s≤budget)
    (head:∀pre node rest s,I pre (node::rest) s →
      ∃steps≤cost node,
        traceAll fit A tape s steps ∧
        ((Abort (runFrom P A tape s steps) ∧ traceSum charge A tape s steps≤budget-used s) ∨
          (I (pre++[node]) rest (runFrom P A tape s steps) ∧ used s≤used (runFrom P A tape s steps) ∧
            traceSum charge A tape s steps≤used (runFrom P A tape s steps)-used s)))
    (rest pre:List BlockNode) (s:MachineState P) (initial:I pre rest s):
    ∃steps≤(rest.map cost).sum,
      traceAll fit A tape s steps ∧
      ((Abort (runFrom P A tape s steps) ∧ traceSum charge A tape s steps≤budget-used s) ∨
        (I (pre++rest) [] (runFrom P A tape s steps) ∧ used s≤used (runFrom P A tape s steps) ∧
          traceSum charge A tape s steps≤used (runFrom P A tape s steps)-used s)):=by
  induction rest generalizing pre s with
  | nil=>
    refine ⟨0,by simp,?_,Or.inr ?_⟩
    · intro i hi;omega
    · exact ⟨by simpa only [List.append_nil,runFrom] using initial,le_rfl,by simp [traceSum,runFrom]⟩
  | cons node rest ih=>
    obtain ⟨first,hFirst,firstFit,outcome⟩:=head pre node rest s initial
    let middle:=runFrom P A tape s first
    rcases outcome with aborted|normal
    · refine ⟨first,?_,firstFit,Or.inl aborted⟩
      simpa only [List.map_cons,List.sum_cons] using hFirst.trans (Nat.le_add_right _ _)
    · obtain ⟨later,hLater,lastFit,lastOutcome⟩:=ih (pre++[node]) middle normal.1
      have execution:runFrom P A tape s (first+later)=runFrom P A tape middle later:=runFrom_add A tape s first later
      have count:=traceSum_add charge A tape s first later
      change traceSum charge A tape s (first+later)=traceSum charge A tape s first+
        traceSum charge A tape middle later at count
      have capMiddle:=bounded (pre++[node]) rest middle normal.1
      have startMono:used s≤used middle:=normal.2.1
      have firstCharge:traceSum charge A tape s first≤used middle-used s:=normal.2.2
      refine ⟨first+later,?_,traceAll_add fit A tape s first later firstFit lastFit,?_⟩
      · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add hFirst hLater
      · rcases lastOutcome with aborted|complete
        · left
          refine ⟨by rw [execution];exact aborted.1,?_⟩
          rw [count]
          have lastCharge:=aborted.2
          change traceSum charge A tape s first+traceSum charge A tape middle later≤budget-used s
          omega
        · right
          refine ⟨?_,?_,?_⟩
          · rw [execution]
            simpa only [List.append_assoc,List.singleton_append] using complete.1
          · rw [execution]
            exact normal.2.1.trans complete.2.1
          · rw [count,execution]
            have lastCharge:=complete.2.2
            have lastMono:used middle≤used (runFrom P A tape middle later):=complete.2.1
            change traceSum charge A tape s first+traceSum charge A tape middle later≤used (runFrom P A tape middle later)-used s
            omega

end SchurFormal.Operational
