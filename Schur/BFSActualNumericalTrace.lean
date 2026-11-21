module
public import Schur.BFSActualNumericalAllPaths
public import Schur.LocalSplitTracedBounds
public import Schur.BFSNumericalTraceLift
public import Schur.SubroutineReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem actual_numerical_all_paths_bounded_traced {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hb : 2 ≤ b) (hm : 1 ≤ p.m) (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*p.m+1<2^b) (hell : 1 ≤ p.ell) (hem : p.ell ≤ p.width)
    (hwb : p.width ≤ b) (hJ : 1 ≤ p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 1200 (by decide))
    (h : SplitInputs (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
      b p used) (storage : StorageInvariant s)
    (hsep : p.input+2*p.m*p.m ≤ p.work) (hBasis : p.basis+2*p.m*p.m ≤ p.work)
    (hused : used ≤ p.cap)
    (bitRoom : s.usedBits+2*p.width*(p.cap-used)≤cap)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀ r,s.naturals r ≤ M) :
    ∃ steps, steps ≤ (p.count+2)*32768*(p.m+1)^3+
        1024*(p.m+1)^2*(p.width+p.terms+1)+1 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits ≤ s.usedBits+2*p.width*(p.m*p.m) ∧
      (t.naturals 198=0 ∨ t.naturals 198=1) ∧
      (t.naturals 197=0 ∨ t.naturals 197=1) ∧
      (t.naturals 198=0 → t.naturals 196 ≤ p.m) ∧
      (used ≤ t.naturals 199 ∧ t.naturals 199 ≤ p.cap) ∧ StorageInvariant t ∧
      (∀ r : Fin (actualLevelProgram.extraNaturals+3), r.val<64 → t.naturals r=s.naturals r) ∧
      (∀ r : Fin actualLevelProgram.realRegisters, r.val<32 → t.reals r=s.reals r) ∧
      CounterFrame actualLocalSplitKernel s t ∧
      (∀ a, (a<p.basis ∨ p.basis+2*p.m*p.m ≤ a) →
        (a<p.work ∨ LocalSplitWorkspace.envelope p.work p.m ≤ a) → t.memory a=s.memory a) ∧
      (∀ r,t.naturals r ≤ M) ∧
      (∀ u,u ≤ steps → ∀ r,(runFrom actualLevelProgram A tape s u).naturals r ≤ M^(2^64)) ∧
      (t.naturals 198=0 → t.naturals 199=
        (if t.naturals 196=0 ∨ t.naturals 196=p.m then used else used+p.m*t.naturals 196)) ∧
      (t.naturals 198=0 → t.usedBits=s.usedBits+2*p.width*(t.naturals 199-used)) ∧
      traceAll (levelDescriptorFits (2*p.width) cap) A tape s steps ∧
      traceSum levelDescriptorCharge A tape s steps≤
        if t.naturals 198=0 then t.naturals 199-used else p.cap-used := by
  let k := actualLocalSplitKernel
  let e := numericalEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  have hStorage := projectState_storageInvariant e.toRegisterEmbedding 0 s storage
  obtain ⟨T,hT,result,reset,through,normal,trace⟩ := RequestFlow.split_entry_all_paths_bounded_traced A tape u b p used
    hb hm hsmall hdecode hell hem hwb hJ hscaled rfl h hStorage hsep hBasis hused bitRoom M res
      (fun r=>hNat (e.naturals r))
  obtain ⟨fpc,fs,fm,fp,fb,fn,_,frameN,frameR,counters⟩ :=
    level_numerical_call k A tape s T hpc result.pc result.status
  let t := runFrom actualLevelProgram A tape s (T+1)
  let middle := runFrom actualLevelProgram A tape s T
  change t.memory=(runFrom splitProgram A tape u T).memory at fm
  have hN (i : Fin (splitProgram.extraNaturals+3)) :
      t.naturals (e.naturals i)=(runFrom splitProgram A tape u T).naturals i := fn i
  have active : ∀ pc,pc≠(5999:Fin (splitProgram.extraLabels+1)) → e.active pc := fun _ hp=>hp
  have returnCode : splitProgram.code 5999=.halt 0 := actualLocalSplitKernel.returnCode
  have sourcePrefix := runFrom_prefix_avoids_halt A tape u T result.status 5999 0 returnCode
  have relation := projectState_relation e.toRegisterEmbedding 0 s hpc
  have lift := runFrom_subroutine e A tape u s relation T (fun i hi _=>active _ (sourcePrefix i hi))
  have middlePC : middle.pc=e.labels 5999 := lift.1.trans (congrArg e.labels result.pc)
  have middleStatus : middle.status=.running := lift.2.2.2.2.2.2.trans result.status
  have endReset := subroutine_return_naturals_bound e 5999 0 returnCode active A tape s T M
    hpc result.status hNat reset
  have callerPrefix := subroutine_prefix_naturals_bound e 5999 0 returnCode active A tape s T
    (M^(2^64)) hpc result.status (fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)) through
  have patched : actualLevelProgram.code (e.labels 5999)=.jump (controlLabel k 74 (by decide)) :=
    level_numerical_return k
  have finish : runFrom actualLevelProgram A tape middle 1=
      {middle with pc:=controlLabel k 74 (by decide)} := by
    apply MultiplyVM.state_ext
    all_goals simp [runFrom,transition,middlePC,middleStatus,patched]
  have returnedNaturals : t.naturals=middle.naturals := by
    change (runFrom actualLevelProgram A tape s (T+1)).naturals=_
    rw [runFrom_add,finish]
  have fullPrefix := prefix_naturals_append A tape s middle T 1 (M^(2^64)) rfl callerPrefix
    (fun i hi r=>by
      interval_cases i
      · exact (endReset r).trans (Nat.le_self_pow (by decide) M)
      · rw [finish];exact (endReset r).trans (Nat.le_self_pow (by decide) M))
  have sourceFit : traceAll (descriptorFits (P:=splitProgram) 3219 128 132 (2*p.width) cap) A tape u T:=by
    intro i hi running descriptor
    have f:=trace.fit i hi running descriptor
    convert f using 1 <;>ring
  obtain ⟨chargeTransport,fit⟩:=actual_numerical_trace_lift A tape s T (2*p.width) hpc result.pc result.status sourceFit
  refine ⟨T+1,by omega,fpc,fs,fp.trans result.precision,fb.trans_le result.bits,?_,?_,?_,?_,
    runFrom_storageInvariant actualLevelProgram A tape s storage (T+1),frameN,frameR,counters,?_,?_,fullPrefix,?_,?_,fit,?_⟩
  · rcases result.flag with hz | ho
    · exact Or.inl ((hN 134).trans hz)
    · exact Or.inr ((hN 134).trans ho)
  · rcases result.identity with hz | ho
    · exact Or.inl ((hN 133).trans hz)
    · exact Or.inr ((hN 133).trans ho)
  · intro flag
    exact (hN 132).trans_le (result.rank ((hN 134).symm.trans flag))
  · exact ⟨result.entries.1.trans_eq (hN 135).symm,(hN 135).trans_le result.entries.2⟩
  · intro a ha hw;rw [fm];exact result.memory a ha hw
  · intro r;rw [returnedNaturals];exact endReset r
  · intro flag
    have hrank : t.naturals 196=(runFrom splitProgram A tape u T).naturals 132 := hN 132
    have husedEq : t.naturals 199=(runFrom splitProgram A tape u T).naturals 135 := hN 135
    rw [husedEq,hrank]
    exact normal.entries ((hN 134).symm.trans flag)
  · intro flag
    have husedEq : t.naturals 199=(runFrom splitProgram A tape u T).naturals 135 := hN 135
    rw [husedEq]
    exact fb.trans (normal.bits ((hN 134).symm.trans flag))

  · rw [chargeTransport]
    have flagEq : t.naturals 198=(runFrom splitProgram A tape u T).naturals 134:=hN 134
    have usedEq : t.naturals 199=(runFrom splitProgram A tape u T).naturals 135:=hN 135
    rw [flagEq,usedEq]
    exact trace.charge

#print axioms actual_numerical_all_paths_bounded_traced
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
