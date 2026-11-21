module
public import Schur.QRFactorSetupBounds
public section
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

theorem factor_column_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState factorProgram) (b width input rbase ubase scratch base j M:ℕ)
    (hb:2≤b) (hj:j<width)
    (h:FactorColumnReady s b width input rbase ubase scratch base j)
    (hlayout:ApplyLayout width (factorWBase width scratch) (base+2*j) (factorApplyWork width scratch))
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hbase:base+2*width≤M) (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M) :
    (∀r,(runFrom factorProgram A tape s (104*width+86)).naturals r≤M) ∧
      ∀u,u≤104*width+86 → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  let p:=factorApplyStart s
  have cp:=factor_apply_start_context s b width input rbase ubase scratch h.context
  have p32:p.naturals 32=width:=by simp [p,factorApplyStart,h.context.order]
  have p33:p.naturals 33=factorWBase width scratch:=by simp [p,factorApplyStart,h.context.wBase]
  have p34:p.naturals 34=base+2*j:=by simp [p,factorApplyStart,h.matrixBase,h.column]
  have p35:p.naturals 35=factorApplyWork width scratch:=by simp [p,factorApplyStart,h.context.workBase]
  have hStart:=factor_apply_start_steps A tape s width j h.pc h.context.status
    h.context.order h.column hj h.context.zero h.context.two
  have ip:StorageInvariant p:=by
    change StorageInvariant (factorApplyStart s)
    rw [←hStart];exact runFrom_storageInvariant factorProgram A tape s h.storage 6
  have np:=factor_apply_start_naturals s base j width M h.matrixBase h.column hj hNat hbase
  let q:=runFrom factorProgram A tape p (104*width+78)
  have hq:=factor_apply_call A tape p b width (factorWBase width scratch) (base+2*j)
    (factorApplyWork width scratch) hb rfl cp.status cp.precision p32 p33 p34 p35 hlayout ip
  have cq:=factor_context_call p q b width input rbase ubase scratch cp hq.1
  have nq:=linked_qr_apply_natural_bounds (factorApplyEmbedding factorFallback) (fun _ h=>h)
    A tape p b width (factorWBase width scratch) (base+2*j) (factorApplyWork width scratch) M
    hb rfl cp.status cp.precision p32 p33 p34 p35 hlayout ip hM np hend
  have qj:q.naturals 54=j:=by
    rw [hq.1.naturals 54 (by decide)];simpa [p,factorApplyStart] using h.column
  have hFinish:=factor_apply_finish_steps A tape q hq.2.1 cq.status cq.one
  have he:runFrom factorProgram A tape s (104*width+86)=factorApplyFinish q:=by
    rw [show 104*width+86=6+((104*width+78)+2) by omega,runFrom_add,hStart,runFrom_add,hFinish]
  constructor
  · rw [he]
    exact factor_apply_finish_naturals q j width M qj hj
      (by rw [←h.context.order];exact hNat 48) nq.2
  · have last:=prefix_naturals_append A tape p q (104*width+78) 2 (M^(2^64)) rfl
      (fun u hu r=>(nq.1 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (factor_control_prefix_naturals A tape q M 2 (by decide) hM hLiteral nq.2)
    rw [show 104*width+86=6+((104*width+78)+2) by omega]
    exact prefix_naturals_append A tape s p 6 ((104*width+78)+2) (M^(2^64)) hStart
      (factor_control_prefix_naturals A tape s M 6 (by decide) hM hLiteral hNat) last

theorem factor_columns_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (initial s:MachineState factorProgram) (b width input rbase ubase scratch base count k M:ℕ)
    (hb:2≤b) (hm:1≤width) (hbase:base+2*width*width+2*width≤scratch)
    (hc:count+k≤width)
    (h:FactorColumnsInvariant initial s b width input rbase ubase scratch base count)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hend:applyWorkspaceEnd width (factorApplyWork width scratch)+1≤M)
    (hLiteral:NativeLiteralBound factorProgram M) :
    (∀r,(runFrom factorProgram A tape s ((104*width+86)*k)).naturals r≤M) ∧
      ∀u,u≤(104*width+86)*k → ∀r,(runFrom factorProgram A tape s u).naturals r≤M^(2^64) := by
  induction k generalizing s count with
  | zero =>
    constructor
    · simpa only [Nat.mul_zero,runFrom] using hNat
    · intro u hu r
      have he:u=0:=by omega
      subst u
      exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ k ih =>
    have hwidth:count<width:=by omega
    have hScratch:scratch≤M:=by rw [←h.ready.context.scratchBase];exact hNat 52
    have first:=factor_column_natural_bounds A tape s b width input rbase ubase scratch base count M
      hb hwidth h.ready (factor_apply_layout width base scratch count hm hbase hwidth)
      hM hNat (by omega) hend hLiteral
    let q:=runFrom factorProgram A tape s (104*width+86)
    have next:=factor_columns_step A tape initial s b width input rbase ubase scratch
      base count hb hm hbase hwidth h
    have tail:=ih q (count+1) (by omega) next first.1
    constructor
    · rw [show (104*width+86)*(k+1)=(104*width+86)+(104*width+86)*k by ring,runFrom_add]
      exact tail.1
    · have result:=prefix_naturals_append A tape s q (104*width+86) ((104*width+86)*k)
        (M^(2^64)) rfl first.2 tail.2
      intro u hu r
      exact result u (by simpa only [Nat.mul_succ,Nat.add_comm] using hu) r

end SchurFormal.QRFactorVM
