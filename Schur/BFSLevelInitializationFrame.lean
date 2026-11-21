module
public import Schur.BFSLevelInitialization
public import Schur.QRStorageFrame
public import Schur.BFSSweepContext
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_initialization_extended_real_frame {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (n frameBase source target : ℕ)
    (hpc : s.pc=(initializationEmbedding k).labels 0) (hs : s.status=.running)
    (hn : s.naturals 64=n) (hf : s.naturals 68=frameBase)
    (hsource : s.naturals 69=source) (htarget : s.naturals 70=target) :
    ∀r : Fin (levelProgram k).realRegisters,r.val < 16 ∨ 18 ≤ r.val →
      (runFrom (levelProgram k) A tape s (8*n*n+24*n+50)).reals r=s.reals r := by
  let e:=initializationEmbedding k
  let u:=projectState e.toRegisterEmbedding 0 s
  let T:=8*n*n+24*n+50
  have run:=BFSInitializationVM.initialization_entry_return A tape u n frameBase source target
    rfl hs hn hf hsource htarget
  have relation:StateRelation e.toRegisterEmbedding u s:=projectState_relation _ 0 s hpc
  have avoids:∀j,j < T → (runFrom BFSInitializationVM.initializationProgram A tape u j).pc≠90:=run.2.2.2.2.2
  intro r hr
  apply subroutine_real_frame e A tape u s relation T (fun j hj=>avoids j hj) r
  intro i heq
  have hv:=congrArg Fin.val heq
  change 16+i.val=r.val at hv
  have hi:i.val < 2:=i.isLt
  omega

theorem level_initialized_real_frame {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (n : ℕ)
    (hpc : s.pc=controlLabel k 0 (by decide)) (hs : s.status=.running) (hn : s.naturals 0=n) :
    ∀r : Fin (levelProgram k).realRegisters,r.val < 16 ∨ 18 ≤ r.val →
      (runFrom (levelProgram k) A tape s (8*n*n+24*n+63)).reals r=s.reals r := by
  let v:=entrySetupAfter k s
  let T:=8*n*n+24*n+50
  let q:=runFrom (levelProgram k) A tape v T
  have entry:=entry_setup_steps k A tape s hpc hs
  have vn:v.naturals 64=n:=by simpa [v,entrySetupAfter,Function.update_apply,Fin.ext_iff] using hn
  have vf:v.naturals 68=s.naturals 10:=by simp [v,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have vm:v.naturals 69=s.naturals 11:=by simp [v,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have vt:v.naturals 70=s.naturals 12:=by simp [v,entrySetupAfter,Function.update_apply,Fin.ext_iff]
  have frame:=level_initialization_extended_real_frame k A tape v n (s.naturals 10) (s.naturals 11)
    (s.naturals 12) rfl hs vn vf vm vt
  obtain ⟨relation,_,_⟩:=level_initialization_call k A tape v n (s.naturals 10) (s.naturals 11)
    (s.naturals 12) rfl hs vn vf vm vt
  have sourceRun:=BFSInitializationVM.initialization_entry_return A tape
    (projectState (initializationEmbedding k).toRegisterEmbedding 0 v) n (s.naturals 10)
      (s.naturals 11) (s.naturals 12) rfl hs vn vf vm vt
  have qpc:q.pc=controlLabel k 290 (by decide):=by
    have hp:=relation.1
    rw [sourceRun.1] at hp
    exact hp
  have qs:q.status=.running:=relation.2.2.2.2.2.2.trans sourceRun.2.1
  let out:MachineState (levelProgram k):={q with pc:=controlLabel k 12 (by decide),naturals:=Function.update q.naturals 3 0}
  have finish:runFrom (levelProgram k) A tape q 2=out:=by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,qpc,qs,out]
  have execution:runFrom (levelProgram k) A tape s (8*n*n+24*n+63)=out:=by
    rw [show 8*n*n+24*n+63=11+(T+2) by dsimp [T];omega,Operational.runFrom_add,entry,Operational.runFrom_add,finish]
  intro r hr
  rw [execution]
  change q.reals r=s.reals r
  rw [frame r hr]
  have different:r≠16:=by intro eq;have hv:=congrArg Fin.val eq;change r.val=16 at hv;omega
  simp only [v,entrySetupAfter,Function.update_apply,if_neg different]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters

theorem level_initialized_context {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k))
    (p : SubdivisionValue.Controls) (d : SweepData) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 0 (by decide)) (ctx : SweepContext k s p d horizontal)
    (storage : StorageInvariant s) :
    let f:=runFrom (levelProgram k) A tape s (8*d.n*d.n+24*d.n+63)
    SweepContext k f p d horizontal ∧ f.naturals 3=0 ∧
      f.naturals 7=s.naturals 7 ∧ f.naturals 8=s.naturals 8 ∧
      f.naturals 58=s.naturals 58 ∧ f.naturals 59=s.naturals 59 ∧
      StorageInvariant f := by
  dsimp only
  let f:=runFrom (levelProgram k) A tape s (8*d.n*d.n+24*d.n+63)
  have ret:=level_initialized_return k A tape s d.n hpc ctx.status ctx.order
  have nr:=ret.2.2.2.2.2
  have rr:=level_initialized_real_frame k A tape s d.n hpc ctx.status ctx.order
  have natural (i : Fin ((levelProgram k).extraNaturals+3)) (hi : i.val<64) :
      f.naturals i=if i.val=3 then 0 else (entrySetupAfter k s).naturals i:=nr i hi
  have real (i : Fin (levelProgram k).realRegisters) (hi : i.val<16) :
      realValue (f.reals i)=realValue (s.reals i):=congrArg realValue (rr i (Or.inl hi))
  have nt (i : Fin ((levelProgram k).extraNaturals+3)) (hi : i.val<64) :
      f.naturals i=if i.val=3 then 0 else (entrySetupAfter k s).naturals i:=natural i hi
  have context : SweepContext k f p d horizontal := by
    refine ⟨⟨ret.2.1, ret.2.2.1.trans ctx.precision,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ctx.magnitude⟩
    · have h : f.naturals 0=s.naturals 0 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 0 (by change (0 : ℕ)<64; decide))
      exact h.trans ctx.order
    · have h : f.naturals 9=s.naturals 9 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 9 (by change (9 : ℕ)<64; decide))
      exact h.trans ctx.schur
    · have h : f.naturals 10=s.naturals 10 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 10 (by change (10 : ℕ)<64; decide))
      exact h.trans ctx.frame
    · have h : f.naturals 11=s.naturals 11 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 11 (by change (11 : ℕ)<64; decide))
      exact h.trans ctx.markers
    · have h : f.naturals 26=s.naturals 26 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 26 (by change (26 : ℕ)<64; decide))
      exact h.trans ctx.scratch
    · have h : f.naturals 52=s.naturals 52 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 52 (by change (52 : ℕ)<64; decide))
      exact h.trans ctx.left
    · have h : f.naturals 53=s.naturals 53 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 53 (by change (53 : ℕ)<64; decide))
      exact h.trans ctx.raw
    · have h : f.naturals 54=s.naturals 54 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 54 (by change (54 : ℕ)<64; decide))
      exact h.trans ctx.basis
    · have h : f.naturals 55=s.naturals 55 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 55 (by change (55 : ℕ)<64; decide))
      exact h.trans ctx.newBasis
    · have h : f.naturals 56=s.naturals 56 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 56 (by change (56 : ℕ)<64; decide))
      exact h.trans ctx.adjoint
    · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 30 (by change (30 : ℕ)<64; decide))
    · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 31 (by change (31 : ℕ)<64; decide))
    · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 29 (by change (29 : ℕ)<64; decide))
    · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 23 (by change (23 : ℕ)<64; decide))
    · exact (real 14 (by change (14 : ℕ)<16; decide)).trans ctx.lower
    · exact (real 10 (by change (10 : ℕ)<16; decide)).trans ctx.upper
    · have h : f.naturals 12=s.naturals 12 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 12 (by change (12 : ℕ)<64; decide))
      exact h.trans ctx.snapshot
    · have h : f.naturals 13=s.naturals 13 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 13 (by change (13 : ℕ)<64; decide))
      exact h.trans ctx.cells
    · have h : f.naturals 14=s.naturals 14 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 14 (by change (14 : ℕ)<64; decide))
      exact h.trans ctx.compact
    · have h : f.naturals 15=s.naturals 15 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 15 (by change (15 : ℕ)<64; decide))
      exact h.trans ctx.localBasis
    · have h : f.naturals 16=s.naturals 16 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 16 (by change (16 : ℕ)<64; decide))
      exact h.trans ctx.workspace
    · have h : f.naturals 17=s.naturals 17 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 17 (by change (17 : ℕ)<64; decide))
      exact h.trans ctx.entryCap
    · have h : f.naturals 18=s.naturals 18 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 18 (by change (18 : ℕ)<64; decide))
      exact h.trans ctx.count
    · have h : f.naturals 19=s.naturals 19 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 19 (by change (19 : ℕ)<64; decide))
      exact h.trans ctx.width
    · have h : f.naturals 20=s.naturals 20 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 20 (by change (20 : ℕ)<64; decide))
      exact h.trans ctx.terms
    · have h : f.naturals 21=s.naturals 21 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 21 (by change (21 : ℕ)<64; decide))
      exact h.trans ctx.ell
    · have h : f.naturals 22=s.naturals 22 := by
        simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using (nr 22 (by change (22 : ℕ)<64; decide))
      exact h.trans ctx.horizontal
    · exact (real 4 (by change (4 : ℕ)<16; decide)).trans ctx.realTwo
    · exact (real 8 (by change (8 : ℕ)<16; decide)).trans ctx.realZero
    · exact (real 9 (by change (9 : ℕ)<16; decide)).trans ctx.realOne
    · exact (real 11 (by change (11 : ℕ)<16; decide)).trans ctx.logTwo
    · exact (real 12 (by change (12 : ℕ)<16; decide)).trans ctx.pi
  refine ⟨context,?_,?_,?_,?_,?_,runFrom_storageInvariant _ A tape s storage _⟩
  · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using
      (nr 3 (by change (3 : ℕ)<64; decide))
  · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using
      (nr 7 (by change (7 : ℕ)<64; decide))
  · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using
      (nr 8 (by change (8 : ℕ)<64; decide))
  · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using
      (nr 58 (by change (58 : ℕ)<64; decide))
  · simpa [entrySetupAfter,Function.update_apply,Fin.ext_iff] using
      (nr 59 (by change (59 : ℕ)<64; decide))

end SchurFormal.BFSLevelVM
