module
public import Schur.QRFactorPrepareBounds
public import Schur.QRFactorUnitBounds
public import Schur.QRFactorAfterUnitBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

structure FactorNativeReady (s:MachineState factorProgram)
    (b width input rbase ubase scratch k:ℕ) : Prop where
  context:FactorContext s b width input rbase ubase scratch
  storage:StorageInvariant s
  pc:s.pc=190
  leading:s.naturals 53=k

theorem factor_reflector_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch:ℕ) (k:Fin width) (M:ℕ)
    (hb:2≤b) (hm:1≤width)
    (hru:rbase+2*width*width≤ubase) (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128)
    (h:FactorNativeReady s b width input rbase ubase scratch k.val)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M)
    (hUnitLiteral:NativeLiteralBound QRUnitVM.unitProgram M)
    (hMaskLiteral:NativeLiteralBound QRTriMaskVM.triMaskProgram M) :
    ∃steps,steps≤1024*(width+1)^2 ∧
      FactorNativeReady (runFrom factorProgram A tape s steps) b width input rbase ubase scratch (k.val+1) ∧
      (∀r,(runFrom factorProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  have hScratch:scratch+4*width+1≤M:=by
    unfold applyWorkspaceEnd applyOutBase applyRightBase factorApplyWork at hend
    omega
  have hMarker:factorApplyWork width scratch+width+1≤M:=by
    unfold applyWorkspaceEnd applyOutBase applyRightBase at hend
    nlinarith
  let pt:=24*width+8*k.val+28
  let p:=runFrom factorProgram A tape s pt
  have hp:=factor_prepare_unit A tape s b width input rbase ubase scratch k h.context h.storage h.pc h.leading
    (by omega) (by omega)
  have np:=factor_prepare_unit_natural_bounds A tape s b width input rbase ubase scratch k M
    h.context h.storage h.pc h.leading (by omega) (by omega) hM hNat (by omega) hLiteral
  have hd:QRReverseVM.ReverseBuffersDisjoint width scratch 2 (factorWBase width scratch) 2:=by
    intro i hi j hj c c' hc hc'
    unfold factorWBase
    omega
  obtain ⟨ut,hut,hq,qpc,qflag,qNat,qPrefix⟩:=factor_unit_call_natural_bounds A tape p b width scratch
    (factorWBase width scratch) k M hb hp.pc hp.context.status hp.context.precision
      hp.input16 hp.input17 hp.input18 hp.input19 hd hp.storage hsmall hM np.1
      (by omega) (by unfold factorWBase;omega) hUnitLiteral
  let q:=runFrom factorProgram A tape p ut
  have cq:FactorContext q b width input rbase ubase scratch:=
    factor_context_call p q b width input rbase ubase scratch hp.context hq
  have iq:StorageInvariant q:=runFrom_storageInvariant factorProgram A tape p hp.storage ut
  have qk:q.naturals 53=k.val:=(hq.naturals 53 (by decide)).trans hp.leading
  let rt:=218*width^2+184*width+4*k.val+60
  have ho:=factor_after_unit A tape q b width input rbase ubase scratch k.val hb hm k.isLt hru hus cq iq qpc qflag qk
  have no:=factor_after_unit_natural_bounds A tape q b width input rbase ubase scratch k.val M
    hb hm k.isLt hru hus cq iq qpc qflag qk hM qNat hend hMarker hLiteral hMaskLiteral
  have he:runFrom factorProgram A tape s (pt+(ut+rt))=runFrom factorProgram A tape q rt:=by
    rw [runFrom_add,runFrom_add]
  refine ⟨pt+(ut+rt),?_,?_,?_,?_⟩
  · dsimp [pt,rt]
    have hk:=k.isLt
    nlinarith
  · rw [he]
    exact ⟨ho.context,ho.storage,ho.pc,ho.leading⟩
  · rw [he];exact no.1
  · exact prefix_naturals_append A tape s p pt (ut+rt) (M^(2^64)) rfl np.2
      (prefix_naturals_append A tape p q ut rt (M^(2^64)) rfl qPrefix no.2)

theorem factor_iterations_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch k remaining M:ℕ)
    (hb:2≤b) (hm:1≤width)
    (hru:rbase+2*width*width≤ubase) (hus:ubase+2*width*width+2*width≤scratch)
    (hsmall:(width:ℝ)*roundingUnit b≤1/128) (hcount:k+remaining≤width)
    (h:FactorNativeReady s b width input rbase ubase scratch k)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M)
    (hUnitLiteral:NativeLiteralBound QRUnitVM.unitProgram M)
    (hMaskLiteral:NativeLiteralBound QRTriMaskVM.triMaskProgram M) :
    ∃steps,steps≤1024*(width+1)^2*remaining ∧
      FactorNativeReady (runFrom factorProgram A tape s steps) b width input rbase ubase scratch (k+remaining) ∧
      (∀r,(runFrom factorProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  induction remaining generalizing s k with
  | zero =>
    refine ⟨0,by omega,?_,hNat,?_⟩
    · simpa only [Nat.add_zero,runFrom] using h
    · intro u hu r
      have he:u=0:=by omega
      subst u
      exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ remaining ih =>
    obtain ⟨first,hFirst,next,nNext,pNext⟩:=factor_reflector_natural_bounds A tape s b width input rbase ubase scratch
      ⟨k,by omega⟩ M hb hm hru hus hsmall h hM hNat hend hLiteral hUnitLiteral hMaskLiteral
    let q:=runFrom factorProgram A tape s first
    obtain ⟨rest,hRest,hr,nr,pr⟩:=ih q (k+1) (by omega) next nNext
    refine ⟨first+rest,?_,?_,?_,?_⟩
    · rw [Nat.mul_succ];omega
    · rw [runFrom_add]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr
    · rw [runFrom_add];exact nr
    · exact prefix_naturals_append A tape s q first rest (M^(2^64)) rfl pNext pr

end SchurFormal.QRFactorVM
