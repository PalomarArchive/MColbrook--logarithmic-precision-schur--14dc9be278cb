module
public import Schur.BFSFrameParentNaturalBounds
public import Schur.BFSIdentityNaturalBounds
public import Schur.BFSLevelIdentity
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def readyBodySteps (m rank : ℕ) (identity : Bool) : ℕ :=
  (if identity then 8*m*m+5*m+17 else 0)+((20*m+4)*m+19)+rankReturnSteps m rank

theorem ready_body_steps_le (m rank : ℕ) (identity : Bool) :
    readyBodySteps m rank identity≤28*m*m+9*m+154 := by
  have ranks:rankReturnSteps m rank≤118:=by unfold rankReturnSteps;split_ifs <;>decide
  cases identity <;>simp only [readyBodySteps,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] <;>nlinarith

theorem ready_body_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal identity : Bool)
    (hpc : s.pc=controlLabel k (if identity then 79 else 90) (by cases identity <;>decide))
    (hs : s.status=.running) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrank : s.naturals 6≤s.naturals 5)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hOrder : s.naturals 3+s.naturals 5≤s.naturals 0)
    (hFrameEnd : s.naturals 10+2*s.naturals 0*(s.naturals 3+s.naturals 5)≤M)
    (hCellFirst : s.naturals 13+4*s.naturals 3+3≤M)
    (hCellChild : s.naturals 13+4*(s.naturals 3+s.naturals 6)+4≤M)
    (hLeader : s.naturals 3+s.naturals 6≤M)
    (hMarkerEnd : s.naturals 11+s.naturals 3+s.naturals 6≤M)
    (hCount : s.naturals 8+1≤M)
    (hSquare : 2*s.naturals 5*s.naturals 5≤M) (hStride : 2*(s.naturals 5+1)≤M)
    (hLocalEnd : s.naturals 15+(s.naturals 5+1)*2*s.naturals 5≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    let T:=readyBodySteps (s.naturals 5) (s.naturals 6) identity
    (∀r,(runFrom (levelProgram k) A tape s T).naturals r≤M) ∧
    (∀u,u≤T → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  cases identity with
  | false =>
    simpa only [readyBodySteps,Bool.false_eq_true,ite_false,Nat.zero_add] using
      frame_parent_natural_bounds k A tape s horizontal hpc hs hh hrank hz h1 h2 M hM hNat
        hOrder hFrameEnd hCellFirst hCellChild hLeader hMarkerEnd hCount literal
  | true =>
    let I:=8*s.naturals 5*s.naturals 5+5*s.naturals 5+17
    let middle:=runFrom (levelProgram k) A tape s I
    obtain ⟨pc,status,_,_,_,nat,_,_⟩:=identity_materialisation k A tape s hpc hs hz h1 h2
    have low (r : Fin ((levelProgram k).extraNaturals+3)) (hr:r.val<32) :
        middle.naturals r=s.naturals r:=nat r (Or.inl hr)
    have copied:=identity_materialisation_natural_bounds k A tape s M hpc hs hz h1 h2 (by omega) hNat hSquare hStride hLocalEnd literal
    have zero:middle.naturals 30=0:=(low 30 (by change 30<32;decide)).trans hz
    have one:middle.naturals 31=1:=(low 31 (by change 31<32;decide)).trans h1
    have two:middle.naturals 29=2:=(low 29 (by change 29<32;decide)).trans h2
    have frames:=frame_parent_natural_bounds k A tape middle horizontal pc status
      ((low 22 (by change 22<32;decide)).trans hh)
      (by rw [low 6 (by change 6<32;decide),low 5 (by change 5<32;decide)];exact hrank)
      zero one two M hM copied.1
      (by rw [low 3 (by change 3<32;decide),low 5 (by change 5<32;decide),low 0 (by change 0<32;decide)];exact hOrder)
      (by rw [low 10 (by change 10<32;decide),low 0 (by change 0<32;decide),low 3 (by change 3<32;decide),low 5 (by change 5<32;decide)];exact hFrameEnd)
      (by rw [low 13 (by change 13<32;decide),low 3 (by change 3<32;decide)];exact hCellFirst)
      (by rw [low 13 (by change 13<32;decide),low 3 (by change 3<32;decide),low 6 (by change 6<32;decide)];exact hCellChild)
      (by rw [low 3 (by change 3<32;decide),low 6 (by change 6<32;decide)];exact hLeader)
      (by rw [low 11 (by change 11<32;decide),low 3 (by change 3<32;decide),low 6 (by change 6<32;decide)];exact hMarkerEnd)
      (by rw [low 8 (by change 8<32;decide)];exact hCount) literal
    rw [low 5 (by change 5<32;decide),low 6 (by change 6<32;decide)] at frames
    change (∀r,(runFrom (levelProgram k) A tape s
      (I+((20*s.naturals 5+4)*s.naturals 5+19)+rankReturnSteps (s.naturals 5) (s.naturals 6))).naturals r≤M) ∧
      (∀u,u≤I+((20*s.naturals 5+4)*s.naturals 5+19)+rankReturnSteps (s.naturals 5) (s.naturals 6) →
        ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128))
    have time:I+(((20*s.naturals 5+4)*s.naturals 5+19)+rankReturnSteps (s.naturals 5) (s.naturals 6))=
        I+((20*s.naturals 5+4)*s.naturals 5+19)+rankReturnSteps (s.naturals 5) (s.naturals 6):=by omega
    constructor
    · rw [←time,runFrom_add];exact frames.1
    · rw [←time]
      exact prefix_naturals_append A tape s middle I _ (M^(2^128)) rfl
        (fun u hu r=>(copied.2 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))) frames.2

#print axioms ready_body_steps_le
#print axioms ready_body_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
