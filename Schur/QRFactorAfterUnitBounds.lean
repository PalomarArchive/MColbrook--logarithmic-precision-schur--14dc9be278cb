module
public import Schur.QRFactorColumnBounds
public import Schur.QRLinkedTriMaskBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem factor_after_unit_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch k M:ℕ)
    (hb:2≤b) (hm:1≤width) (hk:k<width)
    (hru:rbase+2*width*width≤ubase) (hus:ubase+2*width*width+2*width≤scratch)
    (hc:FactorContext s b width input rbase ubase scratch) (hi:StorageInvariant s)
    (hpc:s.pc=570) (hflag:s.naturals 23=0) (hlead:s.naturals 53=k)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hmark:factorApplyWork width scratch+width+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M)
    (hMaskLiteral:NativeLiteralBound QRTriMaskVM.triMaskProgram M) :
    (∀r,(runFrom factorProgram A tape s (218*width^2+184*width+4*k+60)).naturals r≤M) ∧
      ∀u,u≤218*width^2+184*width+4*k+60 → ∀r,
        (runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  let ct:=(104*width+86)*width
  let p:=factorColumnsStart s
  have cp:FactorContext p b width input rbase ubase scratch:=factorColumnsStart_context s b width input rbase ubase scratch hc
  have ep:=factor_columns_start_steps A tape s hpc hc.status hflag hc.zero hc.one
  have ip:StorageInvariant p:=by
    change StorageInvariant (factorColumnsStart s)
    rw [←ep];exact runFrom_storageInvariant _ A tape s hi 5
  have rp:FactorColumnReady p b width input rbase ubase scratch rbase 0:=
    ⟨cp,ip,rfl,by simp [p,factorColumnsStart],by simp [p,factorColumnsStart,hc.rBase]⟩
  let q:=runFrom factorProgram A tape p ct
  have hq:=factor_columns_value A tape p b width input rbase ubase scratch rbase hb hm (by omega) rp
  have cq:FactorContext q b width input rbase ubase scratch:=hq.1.ready.context
  have qchoice:q.naturals 55=0:=by
    rw [hq.1.naturals 55 (by decide) (by decide)];simp [p,factorColumnsStart]
  have qlead:q.naturals 53=k:=by
    rw [hq.1.naturals 53 (by decide) (by decide)];simpa [p,factorColumnsStart] using hlead
  have np:=factor_columns_start_naturals s M hNat
  have nq:=factor_columns_natural_bounds A tape p p b width input rbase ubase scratch rbase 0 width M
    hb hm (by omega) (by omega) (factor_columns_initial p b width input rbase ubase scratch rbase rp)
      hM np hend hLiteral
  let u:=factorColumnsSwitch q
  have cu:FactorContext u b width input rbase ubase scratch:=factorColumnsSwitch_context q b width input rbase ubase scratch cq
  have eu:=factor_columns_switch_steps A tape q width hq.1.ready.pc cq.status cq.order
    hq.1.ready.column qchoice cq.zero cq.one
  have iu:StorageInvariant u:=by
    change StorageInvariant (factorColumnsSwitch q)
    rw [←eu];exact runFrom_storageInvariant _ A tape q hq.1.ready.storage 5
  have ru:FactorColumnReady u b width input rbase ubase scratch ubase 0:=
    ⟨cu,iu,rfl,by simp [u,factorColumnsSwitch],by simp [u,factorColumnsSwitch,cq.uBase]⟩
  let v:=runFrom factorProgram A tape u ct
  have hv:=factor_columns_value A tape u b width input rbase ubase scratch ubase hb hm hus ru
  have cv:FactorContext v b width input rbase ubase scratch:=hv.1.ready.context
  have vchoice:v.naturals 55=1:=by
    rw [hv.1.naturals 55 (by decide) (by decide)];simp [u,factorColumnsSwitch]
  have vlead:v.naturals 53=k:=by
    rw [hv.1.naturals 53 (by decide) (by decide)];simpa [u,factorColumnsSwitch] using qlead
  have nu:=factor_columns_switch_naturals q M hM nq.1
  have nv:=factor_columns_natural_bounds A tape u u b width input rbase ubase scratch ubase 0 width M
    hb hm hus (by omega) (factor_columns_initial u b width input rbase ubase scratch ubase ru)
      hM nu hend hLiteral
  let v0:=factorColumnsExit v
  have cv0:FactorContext v0 b width input rbase ubase scratch:=factorColumnsExit_context v b width input rbase ubase scratch cv
  have ev0:=factor_columns_exit_steps A tape v width hv.1.ready.pc cv.status cv.order
    hv.1.ready.column vchoice cv.one
  let v1:=factorMaskStart v0
  have cv1:FactorContext v1 b width input rbase ubase scratch:=factorMaskStart_context v0 b width input rbase ubase scratch cv0
  have ev1:=factor_mask_start_steps A tape v0 rfl cv0.status cv0.zero cv0.one
  have v16:v1.naturals 16=width:=by simp [v1,factorMaskStart,cv0.order]
  have v17:v1.naturals 17=rbase:=by simp [v1,factorMaskStart,cv0.rBase]
  have v18:v1.naturals 18=factorApplyWork width scratch:=by simp [v1,factorMaskStart,cv0.workBase]
  have v19:v1.naturals 19=k+1:=by simpa [v1,factorMaskStart,v0,factorColumnsExit] using congrArg (fun j:ℕ=>j+1) vlead
  have nv1:=factor_mask_start_naturals v0 k width M vlead hk
    (by rw [←cv.order];exact nv.1 48) nv.1
  let mt:=10*width^2+12*width+4*(k+1)+38
  let z:=runFrom factorProgram A tape v1 mt
  have hz:=factor_mask_call A tape v1 b width rbase (factorApplyWork width scratch) (k+1)
    hb (by omega) (by unfold factorApplyWork;omega) rfl cv1.status cv1.precision v16 v17 v18 v19
  have cz:FactorContext z b width input rbase ubase scratch:=factor_context_call v1 z b width input rbase ubase scratch cv1 hz.1
  have nz:=linked_qr_triMask_natural_bounds (factorMaskEmbedding factorFallback) (fun _ h=>h)
    A tape v1 b width rbase (factorApplyWork width scratch) (k+1) M hb (by omega)
      (by unfold factorApplyWork;omega) rfl cv1.status cv1.precision v16 v17 v18 v19
      hM nv1 hmark hMaskLiteral
  have zk:z.naturals 53=k:=by
    rw [hz.1.naturals 53 (by decide)];simpa [v1,factorMaskStart,v0,factorColumnsExit] using vlead
  have ez:=factor_step_finish_steps A tape z hz.2.1 cz.status cz.one
  have cost:218*width^2+184*width+4*k+60=5+(ct+(5+(ct+(2+(4+(mt+2)))))):=by dsimp [ct,mt];ring
  have he:runFrom factorProgram A tape s (218*width^2+184*width+4*k+60)=factorStepFinish z:=by
    rw [cost,runFrom_add,ep,runFrom_add,runFrom_add,eu,runFrom_add,runFrom_add,ev0,
      runFrom_add,ev1,runFrom_add,ez]
  constructor
  · rw [he];exact factor_step_finish_naturals z k width M zk hk
      (by rw [←cz.order];exact nz.2 48) nz.2
  · have last:=prefix_naturals_append A tape v1 z mt 2 (M^(2^64)) rfl
      (fun t ht i=>(nz.1 t ht i).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (factor_control_prefix_naturals A tape z M 2 (by decide) hM hLiteral nz.2)
    have a:=prefix_naturals_append A tape v0 v1 4 (mt+2) (M^(2^64)) ev1
      (factor_control_prefix_naturals A tape v0 M 4 (by decide) hM hLiteral nv.1) last
    have a2:=prefix_naturals_append A tape v v0 2 (4+(mt+2)) (M^(2^64)) ev0
      (factor_control_prefix_naturals A tape v M 2 (by decide) hM hLiteral nv.1) a
    have a3:=prefix_naturals_append A tape u v ct (2+(4+(mt+2))) (M^(2^64)) rfl nv.2 a2
    have a4:=prefix_naturals_append A tape q u 5 (ct+(2+(4+(mt+2)))) (M^(2^64)) eu
      (factor_control_prefix_naturals A tape q M 5 (by decide) hM hLiteral nq.1) a3
    have a5:=prefix_naturals_append A tape p q ct (5+(ct+(2+(4+(mt+2))))) (M^(2^64)) rfl nq.2 a4
    rw [cost]
    exact prefix_naturals_append A tape s p 5 (ct+(5+(ct+(2+(4+(mt+2)))))) (M^(2^64)) ep
      (factor_control_prefix_naturals A tape s M 5 (by decide) hM hLiteral hNat) a5

end SchurFormal.QRFactorVM
