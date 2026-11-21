module
public import Schur.BFSLevelCounterFrame
public import Schur.BFSLevelReturns
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The actual midpoint call and argument transfers reach the numerical controller. -/
theorem midpoint_to_numerical {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 380 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 35=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    let middle := runFrom (levelProgram k) A tape s 4
    let resumed := {middle with pc:=controlLabel k 53 (by decide)}
    runFrom (levelProgram k) A tape s 26=numericalSetupAfter k resumed ∧
      CounterFrame k s (runFrom (levelProgram k) A tape s 26) ∧
      middle.reals 5=(CellMidpointVM.midpointAfter
        (projectState (midpointEmbedding k).toRegisterEmbedding 0 s) b horizontal).reals 5 := by
  dsimp only
  let e := midpointEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  let middle := runFrom (levelProgram k) A tape s 4
  have hsource := CellMidpointVM.midpoint_steps A tape u b horizontal rfl hs hb hh hrealTwo
  have hpref := CellMidpointVM.midpoint_prefix_avoids_return A tape u b horizontal
    rfl hs hb hh hrealTwo
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have hrun := runFrom_subroutine e A tape u s hrel 4 (fun j hj _=>hpref j hj)
  rw [hsource] at hrun
  rcases hrun with ⟨hPC,hReal,hNat,hMem,hPrec,hBits,hStatus⟩
  have hPC' : middle.pc=controlLabel k 386 (by decide) := hPC
  have hsMid : middle.status=.running := hStatus.trans hs
  have hframe (r : Fin ((levelProgram k).extraNaturals+3)) (hr : r.val<32) :
      middle.naturals r=s.naturals r := by
    exact subroutine_natural_frame e A tape u s hrel 4 (fun j hj=>hpref j hj) r (by
      intro i heq
      have hv := congrArg Fin.val heq
      change 32+i.val=r.val at hv
      omega)
  let resumed : MachineState (levelProgram k) := {middle with pc:=controlLabel k 53 (by decide)}
  have hReturn : runFrom (levelProgram k) A tape middle 1=resumed := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,hPC',hsMid,resumed]
  have hzMid : resumed.naturals 30=0 := (hframe 30 (by change (30:ℕ)<32; decide)).trans hz
  have h1Mid : resumed.naturals 31=1 := (hframe 31 (by change (31:ℕ)<32; decide)).trans h1
  have h2Mid : resumed.naturals 29=2 := (hframe 29 (by change (29:ℕ)<32; decide)).trans h2
  have hSetup := numericalSetup_steps k A tape resumed rfl hsMid hzMid h1Mid h2Mid
  have hTotal : runFrom (levelProgram k) A tape s 26=numericalSetupAfter k resumed := by
    change runFrom (levelProgram k) A tape s (4+1+21)=_
    rw [runFrom_add,runFrom_add,hReturn,hSetup]
  refine ⟨hTotal,?_,hReal 5⟩
  rw [hTotal]
  have hMid : CounterFrame k s middle := linked_call_counter_frame k e 6 0 rfl
    (fun pc hpc=>hpc) (fun i=>Or.inl (by change 32+i.val<58; have hi:=i.isLt; change i.val<5 at hi; omega))
    A tape s 4 hpc (by rw [hsource]; exact hs)
  exact CounterFrame_trans k s resumed _ hMid (numericalSetup_counter_frame k resumed)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
