module
public import Schur.LocalSplitProjectorIdentity
public import Schur.LocalSplitProjectorIdentityBounds
public import Schur.LocalSplitProjectorBoundedCalls
public import Schur.LocalSplitNaturalRoom
public import Schur.ComputedProjector
public import Schur.QRStorageFrame
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

/- The proof is the checked projector_stage_return proof by the rounding_proof
agent, extended with the actual scan-input fields from projectorScanStart. -/
theorem projector_stage_return_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (ctx : SplitThresholdContext s b p used) (hb : 2≤b)
    (hpc : s.pc=2899) (hf : s.naturals 108=0)
    (Y : Matrix (Fin p.m) (Fin p.m) ℂ) (hY : memoryMatrix p.m p.work s.memory=Y)
    (hStore : StorageInvariant s)
    (M:ℕ) (res:SplitNaturalResources p M) (hNat:∀r,s.naturals r≤M) :
    ∃steps≤48*p.m*p.m+5*p.m+46,
      let result:=runFrom splitProgram A tape s steps
      SplitCallFrame s result ∧ result.pc=3080 ∧ SplitThresholdContext result b p used ∧
      memoryMatrix p.m p.work result.memory=ComputedProjector.roundedProjector b Y ∧
      StorageInvariant result ∧
      (∀a,(a<p.work ∨ p.work+4*p.m*p.m≤a) → result.memory a=s.memory a) ∧
      result.naturals 3=2*p.m*p.m ∧ result.naturals 4=p.work ∧
      realValue (result.reals 0)=-(p.R^100/4) ∧ realValue (result.reals 1)=p.R^100/4 ∧
      (∀r,result.naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64)) := by
  let T:=8*p.m*p.m+5*p.m+23
  let u:=runFrom splitProgram A tape s T
  obtain ⟨fu,upc,u3,u4,u5,u6,uI,uY,uoutside⟩:=projector_identity_stage A tape s b p used ctx hb hpc hf
  have cu:=split_threshold_context_call s u b p used ctx fu
  have identityB:=projector_identity_natural_bounds A tape s b p used M ctx hpc hf res hNat
  have room:=split_inverse_natural_room p.work p.m M res.heap
  have uYexact : memoryMatrix p.m p.work u.memory=Y:=uY.trans hY
  obtain ⟨dc,hdc,fd,dpc,dvalue,doutside,dNat,dThrough⟩:=projector_subtract_bounded_call A tape u b (inverseR p.work p.m) p.work p.work
    (1 : Matrix (Fin p.m) (Fin p.m) ℂ) Y upc cu.status cu.precision u3 u4 u5 u6
    (Or.inl (by dsimp [inverseR];omega)) (Or.inl le_rfl)
    (fun i j=>congrFun (congrFun uI i) j) (fun i j=>congrFun (congrFun uYexact i) j) M identityB.1 room.2.1 room.1 room.1
  let d:=runFrom splitProgram A tape u dc
  have cd:=split_threshold_context_call u d b p used cu fd
  let v:=projectorHalfStart d b
  have ev : runFrom splitProgram A tape d 6=v:=projector_half_start_steps A tape d b dpc cd.status cd.precision cd.zero
  have fv:=(projector_fixed_frames d b cd.status).2.2.2.1
  have cv:=split_threshold_context_call d v b p used cd fv
  have vNat:=(projector_fixed_natural_resets d b p used M cd.toSplitContext res dNat).2.2.2.1
  obtain ⟨hc,hhc,fh,hpcHalf,hvalue,houtside,hNatEnd,hThrough⟩:=projector_half_bounded_call A tape v b p.work (roundMatrix b (1-Y)) rfl cv.status cv.precision
    (by simp [v,projectorHalfStart,cd.entries])
    (by simp [v,projectorHalfStart,cd.y,yBase])
    (by simp [v,projectorHalfStart])
    (by simp [v,projectorHalfStart,cd.y,yBase])
    (by simpa [v,projectorHalfStart] using projector_half_value b hb) dvalue M vNat room.1
  let h:=runFrom splitProgram A tape v hc
  have ch:=split_threshold_context_call v h b p used cv fh
  let r:=projectorScanStart h
  have er : runFrom splitProgram A tape h 5=r:=projector_scan_start_steps A tape h hpcHalf ch.status ch.zero
  have fr:=(projector_fixed_frames h b ch.status).2.2.2.2
  have rNat:=(projector_fixed_natural_resets h b p used M ch.toSplitContext res hNatEnd).2.2.2.2
  have frame:=projector_frame_trans s u r fu (projector_frame_trans u d r fd
    (projector_frame_trans d v r fv (projector_frame_trans v h r fh fr)))
  have execution : runFrom splitProgram A tape s (T+(dc+(6+(hc+5))))=r:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,ev,Operational.runFrom_add,er]
  have toD:runFrom splitProgram A tape s (T+dc)=d:=Operational.runFrom_add A tape s T dc
  have toV:runFrom splitProgram A tape s (T+dc+6)=v:=by rw [Operational.runFrom_add,toD,ev]
  have toH:runFrom splitProgram A tape s (T+dc+6+hc)=h:=by rw [Operational.runFrom_add,toV]
  have dB:=prefix_naturals_append A tape s u T dc (M^(2^64)) rfl identityB.2
    (fun k hk j=>(dThrough k hk j).trans (Nat.le_self_pow (by decide) M))
  have vB:=prefix_naturals_append A tape s d (T+dc) 6 (M^(2^64)) toD dB
    (split_fixed_prefix A tape d M 6 res.literals dNat (by decide))
  have hB:=prefix_naturals_append A tape s v (T+dc+6) hc (M^(2^64)) toV vB
    (fun k hk j=>(hThrough k hk j).trans (Nat.le_self_pow (by decide) M))
  have rB:=prefix_naturals_append A tape s h (T+dc+6+hc) 5 (M^(2^64)) toH hB
    (split_fixed_prefix A tape h M 5 res.literals hNatEnd (by decide))
  refine ⟨T+(dc+(6+(hc+5))),by dsimp [T];nlinarith,?_⟩
  rw [execution]
  refine ⟨frame,rfl,split_threshold_context_call s r b p used ctx frame,?_,?_,?_⟩
  · funext i j
    change memoryComplex h.memory p.work p.m i.val j.val=_
    rw [hvalue i j]
    simp [ComputedProjector.roundedProjector,roundedMatrixAdd,sub_eq_add_neg]
  · have exactStore:=runFrom_storageInvariant splitProgram A tape s hStore (T+(dc+(6+(hc+5))))
    rwa [execution] at exactStore
  · refine ⟨?_,by simp [r,projectorScanStart,ch.entries],by simp [r,projectorScanStart,ch.y,yBase],by simp [r,projectorScanStart,ch.lower],by simp [r,projectorScanStart,ch.threshold],rNat,by simpa only [Nat.add_assoc] using rB⟩
    intro a ha
    have outsideY : a<p.work ∨ p.work+2*p.m*p.m≤a:=by
      rcases ha with h|h
      · exact Or.inl h
      · right;nlinarith
    exact (houtside a outsideY).trans ((doutside a outsideY).trans (uoutside a ha))

#print axioms projector_stage_return_bounded
end SchurFormal.LocalSplitVM
