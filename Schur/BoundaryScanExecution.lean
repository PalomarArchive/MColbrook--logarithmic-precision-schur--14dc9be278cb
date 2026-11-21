module
public import Schur.BoundaryScanProgram
public import Schur.PartitionSentinel
public section
namespace SchurFormal.BoundaryScanVM
open SchurFormal.Operational SubdivisionValue
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem scan_total {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (n marker i fuel : ℕ) (s : MachineState boundaryScanProgram)
    (h : Ready s n marker i) (hFuel : i+fuel=n+1) :
    ∃ T,T ≤ 5*fuel+2 ∧
      (runFrom boundaryScanProgram A tape s T).pc=15 ∧
      (runFrom boundaryScanProgram A tape s T).status=.running ∧
      (runFrom boundaryScanProgram A tape s T).memory=s.memory ∧
      (runFrom boundaryScanProgram A tape s T).precision=s.precision ∧
      (runFrom boundaryScanProgram A tape s T).usedBits=s.usedBits := by
  induction fuel generalizing s i with
  | zero =>
    refine ⟨2,by omega,?_⟩
    rw [abort_steps A tape s n marker i h (by omega)]
    exact ⟨rfl,h.status,rfl,rfl,rfl⟩
  | succ fuel ih =>
    have hi : i ≤ n := by omega
    by_cases hz : realValue (s.memory (marker+i))=0
    · obtain ⟨T,hT,hpc,hs,hm,hp,hb⟩ :=
        ih (i+1) (zeroAfter s marker i) (zeroAfter_ready s n marker i h) (by omega)
      refine ⟨5+T,by omega,?_⟩
      rw [MultiplyVM.runFrom_add,zero_steps A tape s n marker i h hi hz]
      exact ⟨hpc,hs,hm,hp,hb⟩
    · refine ⟨6,by omega,?_⟩
      rw [success_steps A tape s n marker i h hi hz]
      exact ⟨rfl,h.status,rfl,rfl,rfl⟩

theorem boundary_entry_total {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker start : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hn : s.naturals 0=n)
    (hm : s.naturals 3=marker) (hstart : s.naturals 4=start)
    (hreal : realValue (s.reals 0)=0) (hstartBound : start ≤ n) :
    ∃ T,T ≤ 5*(n-start)+5 ∧
      (runFrom boundaryScanProgram A tape s T).pc=15 ∧
      (runFrom boundaryScanProgram A tape s T).status=.running ∧
      (runFrom boundaryScanProgram A tape s T).memory=s.memory ∧
      (runFrom boundaryScanProgram A tape s T).precision=s.precision ∧
      (runFrom boundaryScanProgram A tape s T).usedBits=s.usedBits ∧
      ∀t,t < T → (runFrom boundaryScanProgram A tape s t).pc≠15 := by
  obtain ⟨T,hT,hret,hs',hm',hp',hb'⟩ :=
    scan_total A tape n marker (start+1) (n-start) (setupAfter s start)
      (setup_ready s n marker start hs hn hm hreal) (by omega)
  have hRun : runFrom boundaryScanProgram A tape s (3+T)=
      runFrom boundaryScanProgram A tape (setupAfter s start) T := by
    rw [MultiplyVM.runFrom_add,setup_steps A tape s start hpc hs hstart]
  refine ⟨3+T,by omega,?_⟩
  have hActive : (runFrom boundaryScanProgram A tape s (3+T)).status=.running := by rw [hRun]; exact hs'
  refine ⟨by rw [hRun]; exact hret,hActive,?_,?_,?_,?_⟩
  · rw [hRun]; exact hm'
  · rw [hRun]; exact hp'
  · rw [hRun]; exact hb'
  · exact runFrom_prefix_avoids_halt A tape s _ hActive 15 8 rfl

theorem loopAfter_frame (s : MachineState boundaryScanProgram) (marker i k : ℕ) :
    (loopAfter s marker i k).precision=s.precision ∧
      (loopAfter s marker i k).usedBits=s.usedBits ∧
      (loopAfter s marker i k).status=s.status := by
  induction k generalizing s i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => exact ih (zeroAfter s marker i) (i+1)

theorem scanAfter_frame (s : MachineState boundaryScanProgram) (marker start stop : ℕ) :
    (scanAfter s marker start stop).pc=15 ∧
      (scanAfter s marker start stop).naturals 8=stop ∧
      (scanAfter s marker start stop).naturals 10=0 ∧
      (scanAfter s marker start stop).memory=s.memory ∧
      (scanAfter s marker start stop).precision=s.precision ∧
      (scanAfter s marker start stop).usedBits=s.usedBits ∧
      (scanAfter s marker start stop).status=s.status := by
  have hf := loopAfter_frame (setupAfter s start) marker (start+1) (stop-(start+1))
  have hm := loopAfter_memory (setupAfter s start) marker (start+1) (stop-(start+1))
  refine ⟨rfl,?_,?_,hm,hf.1,hf.2.1,hf.2.2⟩
  · simp [scanAfter,successAfter,Fin.ext_iff,boundaryScanProgram]
  · simp [scanAfter,successAfter,Fin.ext_iff,boundaryScanProgram]

theorem scan_partition_parent {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (nodes pre post : List BlockNode) (node : BlockNode)
    (n marker : ℕ) (hparts : nodes=pre++node::post)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n)
    (hpc : s.pc=0) (hs : s.status=.running) (hn : s.naturals 0=n)
    (hm : s.naturals 3=marker) (hstart : s.naturals 4=(pre.map BlockNode.order).sum)
    (hreal : realValue (s.reals 0)=0)
    (hmarkers : ∀j,j ≤ n →
      (realValue (s.memory (marker+j))=0 ↔ partitionMarker nodes n j=false)) :
    let start := (pre.map BlockNode.order).sum
    let stop := start+node.order
    ∃ T,T ≤ 5*node.order+4 ∧
      (runFrom boundaryScanProgram A tape s T).pc=15 ∧
      (runFrom boundaryScanProgram A tape s T).naturals 8=stop ∧
      (runFrom boundaryScanProgram A tape s T).naturals 10=0 ∧
      (runFrom boundaryScanProgram A tape s T).memory=s.memory ∧
      (runFrom boundaryScanProgram A tape s T).precision=s.precision ∧
      (runFrom boundaryScanProgram A tape s T).usedBits=s.usedBits ∧
      (runFrom boundaryScanProgram A tape s T).status=.running := by
  dsimp only
  let start := (pre.map BlockNode.order).sum
  let stop := start+node.order
  obtain ⟨horder,hinside,hend⟩ := partitionMarker_parent_next nodes pre post node n hparts hpos hsum
  have hcount : start+node.order+(post.map BlockNode.order).sum=n := by
    rw [hparts] at hsum
    simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using hsum
  have hstop : stop ≤ n := by dsimp [stop]; omega
  have hlo : start < stop := by dsimp [stop]; omega
  have hzero : ∀j,start < j → j < stop → realValue (s.memory (marker+j))=0 := by
    intro j hj hk
    exact (hmarkers j (by omega)).mpr (hinside j hj hk)
  have hnonzero : realValue (s.memory (marker+stop))≠0 := by
    intro hz
    have hh := (hmarkers stop hstop).mp hz
    rw [hend] at hh
    cases hh
  have hRun := scan_steps A tape s n marker start stop hpc hs hn hm hstart hreal hlo hstop hzero hnonzero
  refine ⟨5*(stop-(start+1))+9,by dsimp [stop]; omega,?_⟩
  rw [hRun]
  have hf := scanAfter_frame s marker start stop
  exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.trans hs⟩
end SchurFormal.BoundaryScanVM
