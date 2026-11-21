module
public import Schur.MainGridSetup
public import Schur.GridOffsetsRefinement
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem grid_setup_context (s:MachineState mainProgram) (b n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (gridSetup s b) n kd kp:=by
  have a:MainScheduleContext (gridSetupOp621 s b) n kd kp:=by
    constructor
    · exact h.status
    · exact h.precision
    · intro i
      have h600:cacheTable i≠cacheN 600:=by
        intro he
        have hv:=congrArg Fin.val (cacheN_injective he)
        change 16+i.val=600 at hv
        have hi:=i.isLt
        omega
      simpa [gridSetupOp621,Function.update_apply,h600] using h.values i
    all_goals simpa [gridSetupOp621,Function.update_apply,cacheN_injective.eq_iff] using
      (by first | exact h.zero | exact h.one | exact h.two | exact h.four | exact h.eight)
  have bctx:MainScheduleContext (gridSetupOp622 (gridSetupOp621 s b) b) n kd kp:=
    main_schedule_context_low_update (gridSetupOp621 s b) n kd kp a 16 (by decide) _ _
  exact ⟨bctx.status,bctx.precision,bctx.values,bctx.zero,bctx.one,bctx.two,bctx.four,bctx.eight⟩

theorem main_grid_setup_values (s:MachineState mainProgram) (n kd kp:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp)
    (he:s.naturals (mainN 137)=n*n)
    (hspacing:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep):
    let out:=gridSetup s (requestedPrecision n kd kp)
    out.pc=mainEmbedding_7.labels 0 ∧ out.usedBits=s.usedBits ∧ out.memory=s.memory ∧
      out.naturals (cacheN 600)=n*n ∧ out.naturals (mainN 16)=(requestParameters n kd kp).mG ∧
      realValue (out.reals (mainR 8))=(2:ℝ)^(3-((requestParameters n kd kp).H:ℤ)) ∧
      ∀j,out.reals (cacheR j)=s.reals (cacheR j):=by
  have h94:cacheTable 94≠cacheN 600:=by
    intro hh
    have hv:=congrArg Fin.val (cacheN_injective hh)
    change 16+94=600 at hv
    omega
  have h0:cacheN 0≠cacheN 600:=fun hh=>by have:=cacheN_injective hh;cases this
  have h0n:cacheN 0≠mainN 16:=cacheN_ne_mainN _ _
  have h600n:cacheN 600≠mainN 16:=cacheN_ne_mainN _ _
  have width:s.naturals (cacheTable 94)=(requestParameters n kd kp).mG:=
    (h.values 94).trans (scheduleValue_gridWord n kd kp hv)
  refine ⟨?_,rfl,rfl,?_,?_,?_,?_⟩
  · apply Fin.ext
    change familyLabelStart mainSources 7=familyLabelStart mainSources 7+0
    omega
  · simp [gridSetup,gridSetupOp621,gridSetupOp622,gridSetupOp623,Function.update_apply,naturalOperation,h600n,he,h.zero]
  · simp [gridSetup,gridSetupOp621,gridSetupOp622,gridSetupOp623,Function.update_apply,naturalOperation,h94,h0,h.zero,width]
  · change realValue (s.reals (cacheR 1))=_
    rw [hspacing,GridOffsetsVM.grid_spacing_dyadic]
    rfl
  · intro j
    have hr:cacheR j≠mainR 8:=cacheR_ne_mainR j 8
    simp [gridSetup,gridSetupOp621,gridSetupOp622,gridSetupOp623,Function.update_apply,hr]

end SchurFormal.MainVM
