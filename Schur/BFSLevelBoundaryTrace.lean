module
public import Schur.BFSLevelCounterFrame
public import Schur.BoundaryScanFrame
public import Schur.BFSLevelReturns
public import Schur.BoundaryScanExecution
public import Schur.StructuralBoundaryCallBounds
public import Schur.MachineNaturalBounds
public import Schur.BFSDescriptorTrace
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Derived from BFSLevelBoundaryFull at the same source clock, with native caps.
A positive old partition supplies the actual next boundary, without a scan oracle. -/
local notation "k" => actualLocalSplitKernel

theorem level_boundary_parent_full_trace {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (nodes pre post : List BlockNode) (node : BlockNode) (n marker : ℕ)
    (hparts : nodes=pre++node::post) (hpos : PositiveNodes nodes)
    (hsum : (nodes.map BlockNode.order).sum=n)
    (hpc : s.pc=controlLabel k 13 (by decide)) (hs : s.status=.running)
    (hn : s.naturals 0=n) (hm : s.naturals 12=marker)
    (hstart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hreal : realValue (s.reals 8)=0)
    (hmarkers : ∀j,j≤n→
      (realValue (s.memory (marker+j))=0 ↔ partitionMarker nodes n j=false))
    (M wordBits:ℕ) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hnBound:n+1≤M) (haddr:marker+n≤M)
    (literal:NativeControl.Compiler.NativeLiteralBound (levelProgram k) M) :
    ∃T,T≤5*node.order+8 ∧
      (∀r,(runFrom (levelProgram k) A tape s T).naturals r≤M) ∧
      (∀u,u≤T → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^6)) ∧
      traceSum levelDescriptorCharge A tape s T=0 ∧
      traceAll (levelDescriptorFits wordBits cap) A tape s T ∧
      let f := runFrom (levelProgram k) A tape s T
      f.pc=controlLabel k 16 (by decide) ∧ f.status=.running ∧
      f.naturals 40=(pre.map BlockNode.order).sum+node.order ∧ f.naturals 42=0 ∧
      f.memory=s.memory ∧ f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val →
        f.naturals r=s.naturals r) ∧
      ∀r : Fin (levelProgram k).realRegisters,r≠16 → f.reals r=s.reals r := by
  let first := boundarySetupAfter k s
  let e := boundaryEmbedding k
  let u := projectState e.toRegisterEmbedding 0 first
  have hSetup := boundarySetup_steps k A tape s hpc hs hz h1 h2
  have hun : u.naturals 0=n := by
    change first.naturals 32=n
    simpa [first,boundarySetupAfter,Function.update_apply,Fin.ext_iff] using hn
  have hum : u.naturals 3=marker := by
    change first.naturals 35=marker
    simpa [first,boundarySetupAfter,Function.update_apply,Fin.ext_iff] using hm
  have hustart : u.naturals 4=(pre.map BlockNode.order).sum := by
    change first.naturals 36=(pre.map BlockNode.order).sum
    simpa [first,boundarySetupAfter,Function.update_apply,Fin.ext_iff] using hstart
  obtain ⟨T,hT,hReturn,hStop,hFlag,hMemory,hPrecision,hBits,hStatus⟩ :=
    BoundaryScanVM.scan_partition_parent A tape u nodes pre post node n marker
      hparts hpos hsum rfl hs hun hum hustart hreal hmarkers
  let middle := runFrom (levelProgram k) A tape first T
  have hrel : StateRelation e.toRegisterEmbedding u first := projectState_relation _ 0 first rfl
  have hpref := runFrom_prefix_avoids_halt A tape u T hStatus 15 8 rfl
  have href := runFrom_subroutine e A tape u first hrel T (fun j hj _=>hpref j hj)
  rcases href with ⟨hMidPC,hMidReal,hMidNat,hMidMemory,hMidPrecision,hMidBits,hMidStatus⟩
  have hPC : middle.pc=controlLabel k 315 (by decide) := by
    rw [hReturn] at hMidPC
    exact hMidPC
  have hStatus' : middle.status=.running := hMidStatus.trans hStatus
  have hNatural : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val →
      middle.naturals r=first.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u first hrel T (fun j hj=>hpref j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 32+i.val=r.val at hv
      have hi : i.val<11 := i.isLt
      rcases hr with hr|hr <;> omega)
  let final : MachineState (levelProgram k) := {middle with pc:=controlLabel k 16 (by decide)}
  have hFinish : runFrom (levelProgram k) A tape middle 1=final := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC,hStatus',final]
  have hRun : runFrom (levelProgram k) A tape s (3+T+1)=final := by
    rw [runFrom_add,runFrom_add,hSetup,hFinish]
  let begin:=(pre.map BlockNode.order).sum
  let stop:=begin+node.order
  obtain ⟨positive,interior,ending⟩:=partitionMarker_parent_next nodes pre post node n hparts hpos hsum
  have sumOrders:begin+node.order+(post.map BlockNode.order).sum=n:=by
    rw [hparts] at hsum
    simpa only [begin,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using hsum
  have stopBound:stop≤n:=by dsimp only [stop];omega
  have strict:begin<stop:=by dsimp only [stop];omega
  have zeros:∀j,begin<j → j<stop → realValue (first.memory (marker+j))=0:=by
    intro j hj hk
    exact (hmarkers j (by omega)).mpr (interior j hj hk)
  have nonzero:realValue (first.memory (marker+stop))≠0:=by
    intro zero
    have hh:=(hmarkers stop stopBound).mp zero
    rw [ending] at hh
    cases hh
  have firstNat:∀r,first.naturals r≤M:=by
    intro r
    simp only [first,boundarySetupAfter,Function.update_apply]
    split_ifs <;> exact hNat _
  have nativeCaps:=linked_boundary_natural_bounds e (fun _ h=>h) A tape first n marker begin stop M T
    rfl hs hun hum hustart hreal strict stopBound zeros nonzero hM firstNat hnBound haddr hReturn hStatus
  have setupPrefix:=runFrom_prefix_naturals_bound A tape s M 6 hM literal hNat
  have tailPrefix:=runFrom_prefix_naturals_bound A tape middle M 6 hM literal nativeCaps.2
  have middleTail:=prefix_naturals_append A tape first middle T 1 (M^(2^6)) rfl nativeCaps.1
    (fun u hu r=>tailPrefix u (by omega) r)
  have totalPrefix:=prefix_naturals_append A tape s first 3 (T+1) (M^(2^6)) hSetup
    (fun u hu r=>setupPrefix u (by omega) r) middleTail
  have initialAvoid:traceAll (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape s 3:=by
    intro i hi
    interval_cases i <;> simp [runFrom,transition,hpc,hs,hz,h1,h2] <;> decide
  have childAvoid:traceAll (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape first T:=by
    intro i hi
    have relation:=runFrom_subroutine e A tape u first hrel i (fun j hj _=>hpref j (by omega))
    rw [relation.1]
    intro equal
    have value:=congrArg Fin.val equal
    change 300+(runFrom BoundaryScanVM.boundaryScanProgram A tape u i).pc.val=4419 at value
    have bound: (runFrom BoundaryScanVM.boundaryScanProgram A tape u i).pc.val<16:=
      (runFrom BoundaryScanVM.boundaryScanProgram A tape u i).pc.isLt
    omega
  have finalAvoid:traceAll (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape middle 1:=by
    intro i hi
    have zero:i=0:=by omega
    subst i
    change middle.pc≠4419
    rw [hPC]
    decide
  have laterAvoid:=traceAll_add (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape first T 1 childAvoid finalAvoid
  have allAvoid:=traceAll_add (fun q:MachineState (levelProgram k)=>q.pc≠4419) A tape s 3 (T+1) initialAvoid
    (by rw [hSetup];exact laterAvoid)
  refine ⟨3+T+1,by omega,?_,?_,?_,?_,?_⟩
  · rw [hRun]
    exact nativeCaps.2
  · simpa only [Nat.add_assoc] using totalPrefix
  · exact traceSum_zero_of_no_hook 4419 192 196 A tape s (3+T+1) (fun i hi=>allAvoid i (by omega))
  · exact traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s (3+T+1) (fun i hi=>allAvoid i (by omega))
  dsimp only
  rw [hRun]
  refine ⟨rfl,hStatus',?_,?_,hMidMemory.trans hMemory,hMidPrecision.trans hPrecision,
    hMidBits.trans hBits,?_,?_⟩
  · exact (hMidNat 8).trans hStop
  · exact (hMidNat 10).trans hFlag
  · intro r hr
    change middle.naturals r=s.naturals r
    rw [hNatural r hr]
    rcases hr with hr|hr
    · have h32 : r≠32 := by intro heq; subst r; change (32:ℕ)<32 at hr; omega
      have h35 : r≠35 := by intro heq; subst r; change (35:ℕ)<32 at hr; omega
      have h36 : r≠36 := by intro heq; subst r; change (36:ℕ)<32 at hr; omega
      simp [first,boundarySetupAfter,Function.update_apply,h32,h35,h36]
    · have h32 : r≠32 := by intro heq; subst r; change (43:ℕ)≤32 at hr; omega
      have h35 : r≠35 := by intro heq; subst r; change (43:ℕ)≤35 at hr; omega
      have h36 : r≠36 := by intro heq; subst r; change (43:ℕ)≤36 at hr; omega
      simp [first,boundarySetupAfter,Function.update_apply,h32,h35,h36]

  · intro r hr
    change middle.reals r=s.reals r
    by_cases h8 : r=8
    · subst r
      have hf := BoundaryScanVM.boundary_real_frame A tape u T 0 (by decide)
      exact (hMidReal 0).trans hf
    · have hf := subroutine_real_frame e A tape u first hrel T
        (fun j hj=>hpref j hj) r (by
          intro i heq
          fin_cases i <;> simp [e,boundaryEmbedding] at heq
          · exact h8 heq.symm
          · exact hr heq.symm)
      exact hf

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
