module
public import Schur.BFSIdentityTrace
public import Schur.BFSFrameCopyTrace
public import Schur.BFSRankTrace
public import Schur.BFSReadyNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem frame_parent_no_hook (k:LocalSplitKernel)
    (hook:Fin ((levelProgram k).extraLabels+1)) (hookBound:1200≤hook.val) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (s:MachineState (levelProgram k))
    (horizontal:Bool) (hpc:s.pc=controlLabel k 90 (by decide)) (hs:s.status=.running)
    (hh:s.naturals 22=if horizontal then 1 else 0) (hrank:s.naturals 6≤s.naturals 5)
    (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    ∀i,i<(20*s.naturals 5+4)*s.naturals 5+19+rankReturnSteps (s.naturals 5) (s.naturals 6)→
      (runFrom (levelProgram k) A tape s i).pc≠hook:=by
  let T:=(20*s.naturals 5+4)*s.naturals 5+19
  let f:=runFrom (levelProgram k) A tape s T
  obtain ⟨pc,status,_,_,_,nat,_,_⟩:=frame_to_cut k A tape s hpc hs hz h1 h2
  change f.pc=controlLabel k 101 (by decide) at pc
  change f.status=.running at status
  change ∀ r : Fin ((levelProgram k).extraNaturals+3),
    (r.val < 32 ∨ 52 ≤ r.val) → r ≠ 24 → f.naturals r=s.naturals r at nat
  have low (j:ℕ) (hj:j<32) (hne:j≠24):
      f.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩:=by
    apply nat _ (Or.inl hj)
    intro eq
    have hv:=congrArg Fin.val eq
    change j=24 at hv
    exact hne hv
  have f5:f.naturals 5=s.naturals 5:=low 5 (by decide) (by decide)
  have f6:f.naturals 6=s.naturals 6:=low 6 (by decide) (by decide)
  have fhor:f.naturals 22=if horizontal then 1 else 0:=(low 22 (by decide) (by decide)).trans hh
  have fr:f.naturals 6≤f.naturals 5:=by rw [f5,f6];exact hrank
  have fz:f.naturals 30=0:=(low 30 (by decide) (by decide)).trans hz
  have fo:f.naturals 31=1:=(low 31 (by decide) (by decide)).trans h1
  have ft:f.naturals 29=2:=(low 29 (by decide) (by decide)).trans h2
  have rest:=rank_return_no_hook k hook hookBound A tape f horizontal pc status fhor fr fz fo ft
  rw [f5,f6] at rest
  exact noHook_append A tape s hook T _
    (frame_copy_no_hook k hook hookBound A tape s hpc hs hz h1 h2) rest

theorem ready_no_hook (k:LocalSplitKernel)
    (hook:Fin ((levelProgram k).extraLabels+1)) (hookBound:1200≤hook.val) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (s:MachineState (levelProgram k))
    (horizontal identity:Bool)
    (hpc:s.pc=controlLabel k (if identity then 79 else 90) (by cases identity <;>decide))
    (hs:s.status=.running) (hh:s.naturals 22=if horizontal then 1 else 0)
    (hrank:s.naturals 6≤s.naturals 5) (hz:s.naturals 30=0) (h1:s.naturals 31=1) (h2:s.naturals 29=2):
    ∀i,i<readyBodySteps (s.naturals 5) (s.naturals 6) identity→
      (runFrom (levelProgram k) A tape s i).pc≠hook:=by
  cases identity with
  | false=>
    simpa only [readyBodySteps,Bool.false_eq_true,ite_false,Nat.zero_add] using
      frame_parent_no_hook k hook hookBound A tape s horizontal hpc hs hh hrank hz h1 h2
  | true=>
    let I:=8*s.naturals 5*s.naturals 5+5*s.naturals 5+17
    let f:=runFrom (levelProgram k) A tape s I
    obtain ⟨pc,status,_,_,_,nat,_,_⟩:=identity_materialisation k A tape s hpc hs hz h1 h2
    change f.pc=controlLabel k 90 (by decide) at pc
    change f.status=.running at status
    change ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32∨41≤r.val→f.naturals r=s.naturals r at nat
    have f5:f.naturals 5=s.naturals 5:=nat 5 (Or.inl (by change (5:ℕ)<32;decide))
    have f6:f.naturals 6=s.naturals 6:=nat 6 (Or.inl (by change (6:ℕ)<32;decide))
    have fhor:f.naturals 22=if horizontal then 1 else 0:=(nat 22 (Or.inl (by change (22:ℕ)<32;decide))).trans hh
    have fr:f.naturals 6≤f.naturals 5:=by rw [f5,f6];exact hrank
    have fz:f.naturals 30=0:=(nat 30 (Or.inl (by change (30:ℕ)<32;decide))).trans hz
    have fo:f.naturals 31=1:=(nat 31 (Or.inl (by change (31:ℕ)<32;decide))).trans h1
    have ft:f.naturals 29=2:=(nat 29 (Or.inl (by change (29:ℕ)<32;decide))).trans h2
    have rest:=frame_parent_no_hook k hook hookBound A tape f horizontal pc status fhor fr fz fo ft
    rw [f5,f6] at rest
    have full:=noHook_append A tape s hook I _ (identity_no_hook k hook hookBound A tape s hpc hs hz h1 h2) rest
    simpa only [readyBodySteps,Bool.true_eq,ite_true,I,Nat.add_assoc] using full

#print axioms frame_parent_no_hook
#print axioms ready_no_hook
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
