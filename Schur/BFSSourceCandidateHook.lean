module
public import Schur.BFSSourceBlockPrefixes
public import Schur.BFSSweepLoadedPrefix
public import Schur.BFSLoadedRequestPrefix
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

/-- Every gated source candidate is observed at the literal sampler descriptor.
Only earlier successful block computations and the current rank probe are used. -/
theorem source_block_candidate_execution {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode) (gridBits initialBits initialEntries : ℕ)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ old,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hInitial : SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s s p d horizontal
      S Q old gridBits [] old 0 initialBits initialEntries)
    (before : List BlockNode) (frames : List FrameData) (node : BlockNode) (rest : List BlockNode)
    (bits entries r : ℕ)
    (hPrefix : BlockPrefix tape p horizontal S old initialBits initialEntries before frames (node::rest) bits entries)
    (hLarge : 1<node.order) (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (hExtract : extractBlockValue S (before.map BlockNode.order).sum node.order=some C)
    (probe : localRankValue p.b p.newtonCount p.magnitude horizontal (node.cell.midpoint horizontal) C=some r)
    (hzero : r≠0) (hfull : r≠node.order) (hFit : entries+node.order*r ≤ p.entryCap) :
    ∃T,T ≤ (before.map (fun node => parentSweepWork p node.order)).sum+
        p.newtonCount*(16384*(node.order+1)^3)+111*node.order*node.order+31*node.order+270 ∧
      let t := runFrom actualLevelProgram A tape s T
      t.pc=(numericalEmbedding actualLocalSplitKernel).labels 3219 ∧ t.status=.running ∧
      t.precision=some p.b ∧ t.usedBits=bits ∧
      t.naturals 192=node.order ∧ t.naturals 193=d.compact ∧ t.naturals 196=r ∧
      t.naturals 207=(if horizontal then 1 else 0) ∧ realValue (t.reals 160)=node.cell.midpoint horizontal ∧
      t.naturals 82=node.order ∧ t.naturals 83=r ∧ t.naturals 80=entries+node.order*r ∧
      t.naturals 80 ≤ t.naturals 73 ∧ factorMemoryMatrix node.order t.memory d.compact=C := by
  obtain ⟨T₁,hT₁,inv⟩ := source_block_prefix_execution A tape s p d horizontal S Q old
    gridBits initialBits initialEntries layout numeric hRoom hRound hInitial before frames (node::rest)
      bits entries hPrefix
  let u := runFrom actualLevelProgram A tape s T₁
  obtain ⟨T₂,hT₂,vpc,vctx,vrep,vstart,_,vorder,vC,vbits,ventries,_,vstore,_⟩ :=
    sweep_loaded_prefix A tape u p d horizontal S Q old frames node rest
      (before.map BlockNode.order).sum C inv.context inv.memory layout inv.storage inv.pc inv.start
      (by omega) hExtract
  let v := runFrom actualLevelProgram A tape u T₂
  have nodeOld : node ∈ old := by rw [BlockPrefix_old_decomposition hPrefix];simp
  have vUsed : v.naturals 7=entries := ventries.trans inv.entries
  obtain ⟨T₃,hT₃,tpc,ts,tp,tbits,tm,ti,tr,th,tc,trows,tcols,tend,tfit,tC⟩ :=
    loaded_request_prefix A tape v p d horizontal S Q old frames node rest
      (before.map BlockNode.order).sum r C vctx vrep layout numeric vstore vpc vstart vorder vC
      (hRound node nodeOld (by omega)) probe hzero hfull (by rw [vUsed];exact hFit)
  let t := runFrom actualLevelProgram A tape v T₃
  have execution : runFrom actualLevelProgram A tape s (T₁+T₂+T₃)=t := by
    rw [Operational.runFrom_add A tape s (T₁+T₂) T₃,
      Operational.runFrom_add A tape s T₁ T₂]
  refine ⟨T₁+T₂+T₃,by nlinarith,?_⟩
  rw [execution]
  refine ⟨tpc,ts,tp,tbits.trans (vbits.trans inv.bit_position),tm,ti,tr,th,tc,trows,tcols,?_,tfit,tC⟩
  rw [vUsed] at tend
  exact tend

end SchurFormal.BFSLevelVM
