module
public import Schur.MainProgramCodes
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem main_state_ext {s t:MachineState mainProgram}
    (hpc:s.pc=t.pc) (hr:s.reals=t.reals) (hn:s.naturals=t.naturals)
    (hm:s.memory=t.memory) (hp:s.precision=t.precision) (hb:s.usedBits=t.usedBits)
    (hs:s.status=t.status):s=t:=by cases s;cases t;simp_all

theorem main_literal_constants (i:Fin 5):
    mainProgram.constants (mainLiteral i)=SamplerEntryVM.constantPrepProgram.constants i:=
  family_literal_constants mainSources 4 i

theorem cacheN_injective:Function.Injective cacheN:=by
  intro i j he
  have hv:=congrArg Fin.val he
  change familyNaturalCount mainSources+512+i.val=familyNaturalCount mainSources+512+j.val at hv
  exact Fin.ext (by omega)

theorem main_entry_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 0) (hs:s.status=.running):
    runFrom mainProgram A tape s 1={s with pc:=mainEntry 0}:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_0]

@[expose] noncomputable def mainCachePrepare (s:MachineState mainProgram):MachineState mainProgram:=
  let a:=Function.update s.naturals (cacheN 0) 0
  let b:=Function.update a (cacheN 1) 1
  let c:=Function.update b (cacheN 2) 2
  let d:=Function.update c (cacheN 3) 4
  let e:=Function.update d (cacheN 4) 8
  {s with pc:=mainPC 6,naturals:=e}

theorem main_cache_prepare_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 1) (hs:s.status=.running):
    runFrom mainProgram A tape s 5=mainCachePrepare s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_1,main_code_2,main_code_3,
    main_code_4,main_code_5,mainCachePrepare]

theorem main_cache_prepare_naturals (s:MachineState mainProgram) (M:ℕ)
    (hM:8≤M) (hNat:∀r,s.naturals r≤M):
    ∀r,(mainCachePrepare s).naturals r≤M:=by
  intro r
  simp only [mainCachePrepare,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem main_cache_instruction (i:Fin 441):
    mainProgram.code (mainPC ⟨6+i.val,by have:=i.isLt;omega⟩)=
      .naturalArithmetic .add (cacheTable i) (mainN ⟨i.val,by have:=i.isLt;omega⟩)
        (cacheN 0) (mainPC ⟨7+i.val,by have:=i.isLt;omega⟩):=by
  rw [main_fallback_code _ (by change 6+i.val<1024;have:=i.isLt;omega)]
  have h:6≤6+i.val ∧ 6+i.val<447:=by have:=i.isLt;omega
  simp only [mainFallback,mainPC,Fin.val_mk]
  rw [dif_pos h]
  simp only [Nat.add_sub_cancel_left]
  congr 1
  apply Fin.ext
  simp only [mainPC,Fin.val_mk]
  omega

end SchurFormal.MainVM

namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false

@[expose] def nativeInstructionLiteral {R N L K:ℕ} (code:Instruction R N L K):ℕ:=
  match code with
  | .natural _ value _=>value
  | _=>0
@[expose] def fixedNativeLiteralCap (P:Program):ℕ:=
  max 2 (Finset.univ.sup (fun pc=>nativeInstructionLiteral (P.code pc)))

theorem fixed_native_literal_cap_ge_two (P:Program):2≤fixedNativeLiteralCap P:=Nat.le_max_left _ _

theorem fixed_native_literal_bound (P:Program) (M:ℕ) (hM:fixedNativeLiteralCap P≤M):
    NativeLiteralBound P M:=by
  intro pc dst value next hc
  have h:nativeInstructionLiteral (P.code pc)≤
      Finset.univ.sup (fun j=>nativeInstructionLiteral (P.code j)):=
    Finset.le_sup (f:=fun j=>nativeInstructionLiteral (P.code j)) (Finset.mem_univ pc)
  rw [hc] at h
  exact h.trans ((Nat.le_max_right 2 _).trans hM)

end SchurFormal.Operational
