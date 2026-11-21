module
public import Schur.BFSDescriptorTrace
public import Schur.BFSLevelNumericalEntry
public import Schur.DescriptorNoHook
public section
namespace SchurFormal.BFSLevelVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters:=⟨by change (224:ℕ)≠0;decide⟩

theorem cells_preparation_no_hook (k : LocalSplitKernel) (hook : Fin ((levelProgram k).extraLabels+1))
    (hookBound : 1200≤hook.val) {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel k 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i,i<38→(runFrom (levelProgram k) A tape s i).pc≠hook := by
  let a:=cellLoadAfter k s
  let middle:=runFrom (levelProgram k) A tape a 4
  let resumed : MachineState (levelProgram k):={middle with pc:=controlLabel k 53 (by decide)}
  have load:=cellLoad_steps k A tape s hpc hs hz h1 h2
  have noLoad:∀i,i<12→(runFrom (levelProgram k) A tape s i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,hpc,hs,hz,h1,h2,naturalOperation,Fin.ext_iff] <;>omega
  have ah:a.naturals 35=if horizontal then 1 else 0:=by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hh
  have a2:realValue (a.reals 4)=2:=by simpa [a,cellLoadAfter,Function.update_apply,Fin.ext_iff] using hrealTwo
  obtain ⟨mp,ms,_,_,_,mn,_,_⟩:=level_midpoint_frame k A tape a b horizontal rfl hs hb ah a2
  change middle.pc=controlLabel k 386 (by decide) at mp
  change middle.status=.running at ms
  have midPrefix:=CellMidpointVM.midpoint_prefix_avoids_return A tape
    (projectState (midpointEmbedding k).toRegisterEmbedding 0 a) b horizontal rfl hs hb ah a2
  have noMid:∀i,i<5→(runFrom (levelProgram k) A tape a i).pc≠hook:=by
    apply subroutine_noHook_through_return (midpointEmbedding k) A tape
      (projectState (midpointEmbedding k).toRegisterEmbedding 0 a) a
      (projectState_relation _ 0 a rfl) hook 4
    · intro pc heq
      have hv:=congrArg Fin.val heq
      change 380+pc.val=hook.val at hv
      have hp:pc.val<7:=pc.isLt
      omega
    · intro i hi _;exact midPrefix i hi
  have ret:runFrom (levelProgram k) A tape middle 1=resumed:=by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,mp,ms,resumed]
  have five:runFrom (levelProgram k) A tape a 5=resumed:=by
    change runFrom (levelProgram k) A tape a (4+1)=_
    rw [runFrom_add,ret]
  have rz:resumed.naturals 30=0:=(mn 30 (Or.inl (by change (30:ℕ)<32;decide))).trans (by simpa [a,cellLoadAfter,Fin.ext_iff] using hz)
  have ro:resumed.naturals 31=1:=(mn 31 (Or.inl (by change (31:ℕ)<32;decide))).trans (by simpa [a,cellLoadAfter,Fin.ext_iff] using h1)
  have rt:resumed.naturals 29=2:=(mn 29 (Or.inl (by change (29:ℕ)<32;decide))).trans (by simpa [a,cellLoadAfter,Fin.ext_iff] using h2)
  have rp:resumed.pc=controlLabel k 53 (by decide):=rfl
  have rs:resumed.status=.running:=ms
  have noSetup:∀i,i<21→(runFrom (levelProgram k) A tape resumed i).pc≠hook:=by
    intro i hi;interval_cases i
    all_goals simp [runFrom,transition,rp,rs,rz,ro,rt,naturalOperation,Fin.ext_iff] <;>omega
  have second:=noHook_append A tape a (hook:Fin ((levelProgram k).extraLabels+1)) 5 21 noMid (by rw [five];exact noSetup)
  have full:=noHook_append A tape s (hook:Fin ((levelProgram k).extraLabels+1)) 12 26 noLoad (by rw [load];exact second)
  exact full

theorem cells_preparation_no_descriptor {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀i,i<38→(runFrom actualLevelProgram A tape s i).pc≠4419 := by
  exact cells_preparation_no_hook actualLocalSplitKernel 4419 (by change 1200≤4419;decide)
    A tape s b horizontal hpc hs hb hh hrealTwo hz h1 h2

theorem cells_preparation_trace_zero {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b wordBits : ℕ) (horizontal : Bool)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide)) (hs : s.status=.running)
    (hb : s.precision=some b) (hh : s.naturals 22=if horizontal then 1 else 0)
    (hrealTwo : realValue (s.reals 4)=2)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    traceSum levelDescriptorCharge A tape s 38=0 ∧
      traceAll (levelDescriptorFits wordBits cap) A tape s 38 := by
  have avoid:=cells_preparation_no_descriptor A tape s b horizontal hpc hs hb hh hrealTwo hz h1 h2
  exact ⟨traceSum_zero_of_no_hook 4419 192 196 A tape s 38 avoid,
    traceAll_fits_of_no_hook 4419 192 196 wordBits A tape s 38 avoid⟩

#print axioms cells_preparation_no_hook
#print axioms cells_preparation_no_descriptor
#print axioms cells_preparation_trace_zero
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
