module
public import Schur.BFSReadyNaturalBounds
public import Schur.BFSLevelExceptions
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def numericalContinuationSteps (m rank identity flag : ℕ) : ℕ :=
  if flag=0 then
    if rank≤m then 5+readyBodySteps m rank (decide (identity≠0)) else 4
  else 2

theorem numerical_continuation_steps_le (m rank identity flag : ℕ) :
    numericalContinuationSteps m rank identity flag≤200*(m+1)^2 := by
  unfold numericalContinuationSteps
  have ready:=ready_body_steps_le m rank (decide (identity≠0))
  split_ifs <;>nlinarith

theorem numerical_continuation_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (M : ℕ) (hM : 4≤M) (hNat : ∀r,s.naturals r≤M)
    (hOrder : s.naturals 3+s.naturals 5≤s.naturals 0)
    (hFrameEnd : s.naturals 10+2*s.naturals 0*(s.naturals 3+s.naturals 5)≤M)
    (hCellEnd : s.naturals 13+4*(s.naturals 3+s.naturals 5)+4≤M)
    (hMarkerEnd : s.naturals 11+s.naturals 3+s.naturals 5≤M)
    (hCount : s.naturals 8+1≤M)
    (hSquare : 2*s.naturals 5*s.naturals 5≤M) (hStride : 2*(s.naturals 5+1)≤M)
    (hLocalEnd : s.naturals 15+(s.naturals 5+1)*2*s.naturals 5≤M)
    (literal : NativeLiteralBound (levelProgram k) M) :
    let T:=numericalContinuationSteps (s.naturals 5) (s.naturals 196) (s.naturals 197) (s.naturals 198)
    (∀r,(runFrom (levelProgram k) A tape s T).naturals r≤M) ∧
    (∀u,u≤T → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  dsimp only [numericalContinuationSteps]
  by_cases flag:s.naturals 198=0
  · simp only [if_pos flag]
    by_cases rank:s.naturals 196≤s.naturals 5
    · simp only [if_pos rank]
      let d:=numericalDecodeAfter k s
      have decoded:=numerical_decode_steps k A tape s hpc hs hz flag rank
      have low (r : Fin ((levelProgram k).extraNaturals+3)) (h6:r≠6) (h7:r≠7) :
          d.naturals r=s.naturals r:=by simp [d,numericalDecodeAfter,Function.update_apply,h6,h7]
      have dpc:d.pc=controlLabel k (if decide (s.naturals 197≠0) then 79 else 90)
          (by split_ifs <;>decide):=by
        by_cases e:s.naturals 197=0 <;>simp [d,numericalDecodeAfter,e]
      have zero:d.naturals 30=0:=by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hz
      have one:d.naturals 31=1:=by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using h1
      have two:d.naturals 29=2:=by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using h2
      have dh:d.naturals 22=if horizontal then 1 else 0:=by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hh
      have dNat:=numerical_decode_natural_reset k s M hNat
      have d5:d.naturals 5=s.naturals 5:=by simp [d,numericalDecodeAfter,Fin.ext_iff]
      have d6:d.naturals 6=s.naturals 196:=by simp [d,numericalDecodeAfter,Fin.ext_iff]
      have rest:=ready_body_natural_bounds k A tape d horizontal (decide (s.naturals 197≠0)) dpc hs dh
        (by rw [d5,d6];exact rank) zero one two M hM dNat
        (by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hOrder)
        (by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hFrameEnd)
        (by simp [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff];omega)
        (by simp [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff];omega)
        (by simp [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff];have hn:=hNat 0;omega)
        (by simp [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff];omega)
        (by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hCount)
        (by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hSquare)
        (by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hStride)
        (by simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hLocalEnd) literal
      rw [d5,d6] at rest
      constructor
      · rw [runFrom_add,decoded];exact rest.1
      · exact prefix_naturals_append A tape s d 5 _ (M^(2^128)) decoded
          (fun u hu r=>(sweep_fixed_prefix_naturals k A tape s M 5 (by omega) literal hNat (by decide) u hu r).trans
            (Nat.pow_le_pow_right (by omega) (by decide))) rest.2
    · simp only [if_neg rank]
      have execution:=rank_failure_return k A tape s hpc hs hz flag (by omega)
      constructor
      · rw [execution]
        intro r
        simp only [rankExceptionAfter,Function.update_apply]
        split_ifs <;>first | exact hNat _ | omega
      · intro u hu r
        exact runFrom_prefix_naturals_bound A tape s M 128 (by omega) literal hNat u (by omega) r
  · simp only [if_neg flag]
    have execution:=numerical_failure_return k A tape s hpc hs hz flag
    constructor
    · rw [execution]
      intro r
      simp only [exceptionFlagAfter,Function.update_apply]
      split_ifs <;>first | exact hNat _ | omega
    · intro u hu r
      exact runFrom_prefix_naturals_bound A tape s M 128 (by omega) literal hNat u (by omega) r

#print axioms numerical_continuation_steps_le
#print axioms numerical_continuation_natural_bounds
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
