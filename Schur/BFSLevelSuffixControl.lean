module
public import Schur.BFSLevelSuffixContext
public import Schur.BFSLevelSuffixGuard
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

inductive SuffixSetup where
  | guard (site : SuffixGuardSite)
  | multiply (site : MultiplySite)
  | adjoint | mask

@[expose] def suffixSetupAfter (k : LocalSplitKernel) : SuffixSetup → MachineState (levelProgram k) → MachineState (levelProgram k)
  | .guard .frame=>guardYSetupAfter k
  | .guard .basis=>guardQSetupAfter k
  | .guard .left=>guardLeftSetupAfter k
  | .guard .raw=>guardRawSetupAfter k
  | .multiply .basis=>multiplyQSetupAfter k
  | .multiply .left=>multiplyLeftSetupAfter k
  | .multiply .raw=>multiplyRawSetupAfter k
  | .adjoint=>adjointSetupAfter k
  | .mask=>maskSetupAfter k

@[expose] def suffixSetupStart : SuffixSetup → ℕ
  | .guard .frame=>1100 | .guard .basis=>1114 | .guard .left=>1131 | .guard .raw=>1145
  | .multiply .basis=>1110 | .multiply .left=>1127 | .multiply .raw=>1141
  | .adjoint=>1124 | .mask=>1155

theorem suffixSetupStart_le (phase : SuffixSetup) : suffixSetupStart phase ≤ 1200 := by
  cases phase with
  | guard site=>cases site <;>decide
  | multiply site=>cases site <;>decide
  | adjoint=>decide
  | mask=>decide

@[expose] def suffixSetupCost : SuffixSetup → ℕ
  | .guard _=>9 | .multiply _=>4 | .adjoint=>3 | .mask=>3

theorem suffix_setup_steps {n cap : ℕ}
    (k : LocalSplitKernel) (phase : SuffixSetup)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k))
    (hpc : s.pc=controlLabel k (suffixSetupStart phase) (suffixSetupStart_le phase))
    (hs : s.status=.running) (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    runFrom (levelProgram k) A tape s (suffixSetupCost phase)=suffixSetupAfter k phase s := by
  cases phase with
  | guard site=>
    cases site with
    | frame=>exact guardYSetup_steps k A tape s hpc hs hz h1 h2
    | basis=>exact guardQSetup_steps k A tape s hpc hs hz h1 h2
    | left=>exact guardLeftSetup_steps k A tape s hpc hs hz h1 h2
    | raw=>exact guardRawSetup_steps k A tape s hpc hs hz h1 h2
  | multiply site=>
    cases site with
    | basis=>exact multiplyQSetup_steps k A tape s hpc hs hz h1 h2
    | left=>exact multiplyLeftSetup_steps k A tape s hpc hs hz h1 h2
    | raw=>exact multiplyRawSetup_steps k A tape s hpc hs hz h1 h2
  | adjoint=>exact adjointSetup_steps k A tape s hpc hs hz h1 h2
  | mask=>exact maskSetup_steps k A tape s hpc hs hz h1 h2

theorem suffix_setup_frame (k : LocalSplitKernel) (phase : SuffixSetup)
    (s : MachineState (levelProgram k)) (hs : s.status=.running) :
    SuffixCallFrame k s (suffixSetupAfter k phase s) := by
  have hN : ∀(r : Fin 256),r.val<32  ∨  52 ≤ r.val  →  r ≠ 32  ∧  r ≠ 35  ∧  r ≠ 36  ∧  r ≠ 37:=by
    intro r hr
    repeat' constructor
    all_goals intro h;have hv:=congrArg Fin.val h;norm_num at hv;rcases hr with hr|hr <;>omega
  have hR : ∀(r : Fin 224),r.val<16  ∨  28 ≤ r.val  →  r ≠ 16  ∧  r ≠ 17:=by
    intro r hr
    constructor
    all_goals intro h;have hv:=congrArg Fin.val h;norm_num at hv;rcases hr with hr|hr <;>omega
  cases phase with
  | guard site=>
    cases site with
    | frame=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,guardYSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro r hr
        have h:=hR r hr
        simp [suffixSetupAfter,guardYSetupAfter,Function.update_apply,h.1,h.2]
    | basis=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,guardQSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro r hr
        have h:=hR r hr
        simp [suffixSetupAfter,guardQSetupAfter,Function.update_apply,h.1,h.2]
    | left=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,guardLeftSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro r hr
        have h:=hR r hr
        simp [suffixSetupAfter,guardLeftSetupAfter,Function.update_apply,h.1,h.2]
    | raw=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,guardRawSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro r hr
        have h:=hR r hr
        simp [suffixSetupAfter,guardRawSetupAfter,Function.update_apply,h.1,h.2]
  | multiply site=>
    cases site with
    | basis=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,multiplyQSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro _ _;rfl
    | left=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,multiplyLeftSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro _ _;rfl
    | raw=>
      refine ⟨hs,rfl,rfl,?_,?_⟩
      · intro r hr
        have h:=hN r hr
        simp [suffixSetupAfter,multiplyRawSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
      · intro _ _;rfl
  | adjoint=>
    refine ⟨hs,rfl,rfl,?_,?_⟩
    · intro r hr
      have h:=hN r hr
      simp [suffixSetupAfter,adjointSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
    · intro _ _;rfl
  | mask=>
    refine ⟨hs,rfl,rfl,?_,?_⟩
    · intro r hr
      have h:=hN r hr
      simp [suffixSetupAfter,maskSetupAfter,Function.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
    · intro _ _;rfl

theorem suffix_setup_memory_outside (k : LocalSplitKernel) (phase : SuffixSetup)
    (s : MachineState (levelProgram k)) (a : ℕ) (ha : a ≠ s.naturals 26) :
    (suffixSetupAfter k phase s).memory a=s.memory a := by
  cases phase with
  | guard site=>cases site <;>simp [suffixSetupAfter,guardYSetupAfter,guardQSetupAfter,guardLeftSetupAfter,guardRawSetupAfter,Function.update_apply,ha]
  | multiply site=>cases site <;>rfl
  | adjoint=>rfl
  | mask=>rfl

@[expose] def suffixGuardNext : SuffixGuardSite → ℕ
  | .frame=>1110 | .basis=>1124 | .left=>1141 | .raw=>1155

theorem suffixGuardNext_le (site : SuffixGuardSite) : suffixGuardNext site ≤ 1200 := by cases site <;>decide

@[expose] def suffixGuardDecoded (k : LocalSplitKernel) (site : SuffixGuardSite)
    (s : MachineState (levelProgram k)) : MachineState (levelProgram k) :=
  {s with pc:=if s.naturals 41=0 then controlLabel k (suffixGuardNext site) (suffixGuardNext_le site)
    else controlLabel k 1198 (by decide)}

theorem suffix_guard_decode_steps {n cap : ℕ}
    (k : LocalSplitKernel) (site : SuffixGuardSite)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (hs : s.status=.running) (hz : s.naturals 30=0)
    (hpc : s.pc=(suffixGuardEmbedding k site).labels 12) :
    runFrom (levelProgram k) A tape s 2=suffixGuardDecoded k site s := by
  cases site with
  | frame=>
    change s.pc=controlLabel k 712 (by decide) at hpc
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hpc,hs,hz,suffixGuardDecoded,suffixGuardNext,level_guardY_return]
  | basis=>
    change s.pc=controlLabel k 732 (by decide) at hpc
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hpc,hs,hz,suffixGuardDecoded,suffixGuardNext,level_guardQ_return]
  | left=>
    change s.pc=controlLabel k 752 (by decide) at hpc
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hpc,hs,hz,suffixGuardDecoded,suffixGuardNext,level_guardLeft_return]
  | raw=>
    change s.pc=controlLabel k 772 (by decide) at hpc
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hpc,hs,hz,suffixGuardDecoded,suffixGuardNext,level_guardRaw_return]

theorem suffix_guard_decode_frame (k : LocalSplitKernel) (site : SuffixGuardSite)
    (s : MachineState (levelProgram k)) (hs : s.status=.running) :
    SuffixCallFrame k s (suffixGuardDecoded k site s) :=
  ⟨hs,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
