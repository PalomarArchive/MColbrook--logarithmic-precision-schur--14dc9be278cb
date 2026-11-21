module
public import Schur.MainSubdivisionSetup
public import Schur.MainSamplerResources
public import Schur.MainRegisterFacts
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem subdivision_setup_metadata (s : MachineState mainProgram) (b : ℕ) :
    (subdivisionSetup s b).memory=s.memory ∧
    (subdivisionSetup s b).usedBits=s.usedBits ∧
    (subdivisionSetup s b).precision=s.precision ∧
    (subdivisionSetup s b).status=s.status := ⟨rfl,rfl,rfl,rfl⟩

theorem subdivision_setup_cache_naturals (s : MachineState mainProgram) (b : ℕ) :
    ∀j,(subdivisionSetup s b).naturals (cacheN j)=s.naturals (cacheN j) := by
  intro j
  simp [subdivisionSetup,subdivisionSetupOp720,subdivisionSetupOp721,subdivisionSetupOp722,subdivisionSetupOp723,subdivisionSetupOp724,subdivisionSetupOp725,subdivisionSetupOp726,subdivisionSetupOp727,subdivisionSetupOp728,subdivisionSetupOp729,subdivisionSetupOp730,subdivisionSetupOp731,subdivisionSetupOp732,subdivisionSetupOp733,subdivisionSetupOp734,subdivisionSetupOp735,subdivisionSetupOp736,subdivisionSetupOp737,subdivisionSetupOp738,subdivisionSetupOp739,subdivisionSetupOp740,subdivisionSetupOp741,subdivisionSetupOp742,subdivisionSetupOp743,subdivisionSetupOp744,subdivisionSetupOp745,subdivisionSetupOp746,subdivisionSetupOp747,subdivisionSetupOp748,subdivisionSetupOp749,subdivisionSetupOp750,subdivisionSetupOp751,subdivisionSetupOp752,Function.update_apply,cacheN_ne_mainN]

theorem subdivision_setup_cache_reals (s : MachineState mainProgram) (b : ℕ) :
    ∀j,(subdivisionSetup s b).reals (cacheR j)=s.reals (cacheR j) := by
  intro j
  have diff4 : cacheR j≠mainR 4:=cacheR_ne_mainR j 4
  have diff8 : cacheR j≠mainR 8:=cacheR_ne_mainR j 8
  have diff9 : cacheR j≠mainR 9:=cacheR_ne_mainR j 9
  have diff10 : cacheR j≠mainR 10:=cacheR_ne_mainR j 10
  have diff11 : cacheR j≠mainR 11:=cacheR_ne_mainR j 11
  have diff12 : cacheR j≠mainR 12:=cacheR_ne_mainR j 12
  have diff14 : cacheR j≠mainR 14:=cacheR_ne_mainR j 14
  simp [subdivisionSetup,subdivisionSetupOp720,subdivisionSetupOp721,subdivisionSetupOp722,subdivisionSetupOp723,subdivisionSetupOp724,subdivisionSetupOp725,subdivisionSetupOp726,subdivisionSetupOp727,subdivisionSetupOp728,subdivisionSetupOp729,subdivisionSetupOp730,subdivisionSetupOp731,subdivisionSetupOp732,subdivisionSetupOp733,subdivisionSetupOp734,subdivisionSetupOp735,subdivisionSetupOp736,subdivisionSetupOp737,subdivisionSetupOp738,subdivisionSetupOp739,subdivisionSetupOp740,subdivisionSetupOp741,subdivisionSetupOp742,subdivisionSetupOp743,subdivisionSetupOp744,subdivisionSetupOp745,subdivisionSetupOp746,subdivisionSetupOp747,subdivisionSetupOp748,subdivisionSetupOp749,subdivisionSetupOp750,subdivisionSetupOp751,subdivisionSetupOp752,Function.update_apply,diff4,diff8,diff9,diff10,diff11,diff12,diff14]

theorem subdivision_setup_context (s : MachineState mainProgram) (b n kd kp : ℕ)
    (ctx : MainScheduleContext s n kd kp) :
    MainScheduleContext (subdivisionSetup s b) n kd kp :=
  main_context_transport s _ n kd kp ctx ctx.status rfl (subdivision_setup_cache_naturals s b)

theorem subdivision_setup_natural_reset (s : MachineState mainProgram) (b M : ℕ)
    (zero : s.naturals (cacheN 0)=0) (hNat : ∀j,s.naturals j≤M) :
    ∀j,(subdivisionSetup s b).naturals j≤M := by
  classical
  have choose (c : Prop) [Decidable c] (x y : ℕ) (hx : x≤M) (hy : y≤M) :
      (if c then x else y)≤M := by split_ifs <;> assumption
  intro j
  simp [subdivisionSetup,subdivisionSetupOp720,subdivisionSetupOp721,subdivisionSetupOp722,subdivisionSetupOp723,subdivisionSetupOp724,subdivisionSetupOp725,subdivisionSetupOp726,subdivisionSetupOp727,subdivisionSetupOp728,subdivisionSetupOp729,subdivisionSetupOp730,subdivisionSetupOp731,subdivisionSetupOp732,subdivisionSetupOp733,subdivisionSetupOp734,subdivisionSetupOp735,subdivisionSetupOp736,subdivisionSetupOp737,subdivisionSetupOp738,subdivisionSetupOp739,subdivisionSetupOp740,subdivisionSetupOp741,subdivisionSetupOp742,subdivisionSetupOp743,subdivisionSetupOp744,subdivisionSetupOp745,subdivisionSetupOp746,subdivisionSetupOp747,subdivisionSetupOp748,subdivisionSetupOp749,subdivisionSetupOp750,subdivisionSetupOp751,subdivisionSetupOp752,naturalOperation,heapBaseRegister,cacheTable,cacheN_ne_mainN,
    Function.update_apply,zero]
  repeat' first | exact hNat _ | exact Nat.zero_le _ | apply choose

theorem subdivision_setup_natural_bounds {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState mainProgram) (b M : ℕ)
    (hpc : s.pc=mainPC 720) (hs : s.status=.running) (hp : s.precision=some b)
    (zero : s.naturals (cacheN 0)=0) (hM : 2≤M)
    (literal : NativeLiteralBound mainProgram M) (hNat : ∀j,s.naturals j≤M) :
    (∀j,(subdivisionSetup s b).naturals j≤M) ∧
      ∀t,t≤33 → ∀j,(runFrom mainProgram A tape s t).naturals j≤M^(2^48) := by
  refine ⟨subdivision_setup_natural_reset s b M zero hNat,?_⟩
  intro t ht j
  exact runFrom_prefix_naturals_bound A tape s M 48 hM literal hNat t (by omega) j

end SchurFormal.MainVM

