module
public import Schur.MainFormationPreparation
public import Schur.MainSamplerResources
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

theorem formation_setup_metadata (s:MachineState mainProgram) (b:ℕ):
    (formationSetup s b).memory=s.memory ∧ (formationSetup s b).usedBits=s.usedBits ∧
    (formationSetup s b).precision=s.precision ∧ (formationSetup s b).status=s.status:=⟨rfl,rfl,rfl,rfl⟩

theorem formation_setup_cache_frames (s:MachineState mainProgram) (b:ℕ):
    (∀j,(formationSetup s b).naturals (cacheN j)=s.naturals (cacheN j)) ∧
    (∀j,(formationSetup s b).reals (cacheR j)=s.reals (cacheR j)):=by
  constructor
  all_goals intro j
  all_goals simp [formationSetup,formationSetupOp550,formationSetupOp551,formationSetupOp552,formationSetupOp553,formationSetupOp554,formationSetupOp555,formationSetupOp556,formationSetupOp557,formationSetupOp558,formationSetupOp559,formationSetupOp560,formationSetupOp561,Function.update_apply,cacheN_ne_mainN,cacheR_ne_mainR]
  all_goals
    have n34 : cacheR j≠mainR 34:=cacheR_ne_mainR j 34
    have n33 : cacheR j≠mainR 33:=cacheR_ne_mainR j 33
    have n32 : cacheR j≠mainR 32:=cacheR_ne_mainR j 32
    simp only [if_neg n34,if_neg n33,if_neg n32]

theorem formation_setup_natural_reset (s:MachineState mainProgram) (b M:ℕ)
    (hz:s.naturals (cacheN 0)=0) (hNat:∀j,s.naturals j≤M):
    ∀j,(formationSetup s b).naturals j≤M:=by
  intro j
  simp [formationSetup,formationSetupOp550,formationSetupOp551,formationSetupOp552,formationSetupOp553,formationSetupOp554,formationSetupOp555,formationSetupOp556,formationSetupOp557,formationSetupOp558,formationSetupOp559,formationSetupOp560,formationSetupOp561,naturalOperation,heapBaseRegister,cacheTable,cacheN_ne_mainN,hz,Function.update_apply]
  split_ifs <;> exact hNat _

theorem formation_setup_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b M:ℕ)
    (hpc:s.pc=mainPC 550) (hs:s.status=.running) (hp:s.precision=some b)
    (hz:s.naturals (cacheN 0)=0) (hM:2≤M)
    (hLiteral:NativeLiteralBound mainProgram M) (hNat:∀j,s.naturals j≤M):
    (∀j,(formationSetup s b).naturals j≤M) ∧
    ∀u,u≤12→∀j,(runFrom mainProgram A tape s u).naturals j≤M^(2^16):=by
  refine ⟨formation_setup_natural_reset s b M hz hNat,?_⟩
  intro u hu j
  exact runFrom_prefix_naturals_bound A tape s M 16 hM hLiteral hNat u (by omega) j

end SchurFormal.MainVM
