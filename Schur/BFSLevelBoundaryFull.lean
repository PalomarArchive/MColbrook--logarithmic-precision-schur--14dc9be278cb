module
public import Schur.BFSLevelCounterFrame
public import Schur.BoundaryScanFrame
public import Schur.BFSLevelReturns
public import Schur.BoundaryScanExecution
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- A positive old partition supplies the actual next boundary, without a scan oracle. -/
theorem level_boundary_parent_full {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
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
      (realValue (s.memory (marker+j))=0 ↔ partitionMarker nodes n j=false)) :
    ∃T,T≤5*node.order+8 ∧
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
  refine ⟨3+T+1,by omega,?_⟩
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
