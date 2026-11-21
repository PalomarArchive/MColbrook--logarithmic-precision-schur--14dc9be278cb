module
public import Schur.BFSReadyNaturalBounds
public import Schur.BFSFrameParentAllPaths
public import Schur.BFSIdentityMemory
public import Schur.BFSSweepLayout
public import Schur.BFSFrameParentProtectedPrefix
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem ready_marker_partition {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState (levelProgram k)) (p : Controls) (d : SweepData) (horizontal identity : Bool)
    (pre rest : List BlockNode) (node : BlockNode) (rank : Fin (node.order+1))
    (ctx : SweepContext k s p d horizontal) (layout : SweepStaticLayout d)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (hpc : s.pc=controlLabel k (if identity then 79 else 90) (by cases identity <;>decide))
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 4=s.naturals 3+node.order)
    (hOrder : s.naturals 5=node.order) (hRank : s.naturals 6=rank.val) :
    let f := runFrom (levelProgram k) A tape s (readyBodySteps node.order rank.val identity)
    f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 4 ∧
      f.naturals 8=s.naturals 8+(if 0<rank.val ∧ rank.val<node.order then 1 else 0) ∧
      f.naturals 7=s.naturals 7 ∧ SweepControlFrame k s f ∧
      MarkerPartition f.memory d.n d.markers (pre++splitChildren node horizontal rank++rest) ∧
      (∀i,i≠SweepBuffer.frame → i≠.cells → i≠.markers → ∀a,InSweepBuffer d.buffers d.n i a →
        f.memory a=s.memory a) ∧
      (∀a,a<d.frame → a<d.cells → a<d.markers → a<d.localBasis → f.memory a=s.memory a) := by
  have baseCase (u : MachineState (levelProgram k))
      (c : SweepContext k u p d horizontal)
      (part : MarkerPartition u.memory d.n d.markers (pre++node::rest))
      (pc : u.pc=controlLabel k 90 (by decide))
      (start : u.naturals 3=(pre.map BlockNode.order).sum)
      (stop : u.naturals 4=u.naturals 3+node.order)
      (order : u.naturals 5=node.order) (r : u.naturals 6=rank.val) :=
    frame_parent_all_paths k A tape u horizontal d.buffers pre rest node rank part layout.sweep pc c.status
      c.order start stop order r c.frame c.markers c.cells c.horizontal c.zero c.one c.two
        (by rw [c.realOne];norm_num)
  have basePrefix (u : MachineState (levelProgram k))
      (c : SweepContext k u p d horizontal)
      (part : MarkerPartition u.memory d.n d.markers (pre++node::rest))
      (pc : u.pc=controlLabel k 90 (by decide))
      (start : u.naturals 3=(pre.map BlockNode.order).sum)
      (order : u.naturals 5=node.order) (r : u.naturals 6=rank.val)
      (a : ℕ) (haFrame : a<d.frame) (haCells : a<d.cells) (haMarker : a<d.markers) :
      (runFrom (levelProgram k) A tape u
        ((20*node.order+4)*node.order+19+rankReturnSteps node.order rank.val)).memory a=u.memory a := by
    have bound:=MarkerPartition.parent_bound u.memory d.n d.markers pre rest node part
    have h:=frame_parent_protected_prefix k A tape u horizontal pc c.status c.horizontal
      (by rw [r,order];exact Nat.le_of_lt_succ rank.isLt)
      (by rw [order];exact bound.1) (by rw [start,order,c.order];exact bound.2)
      c.zero c.one c.two a (by rw [c.frame];exact haFrame)
      (by rw [c.cells];exact haCells) (by rw [c.markers];exact haMarker)
    simpa only [order,r] using h
  cases identity with
  | false =>
    have h:=baseCase s ctx partition hpc hStart hStop hOrder hRank
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at h
    have finalStart := h.2.2.2.2.1.trans hStop.symm
    simpa only [readyBodySteps,Bool.false_eq_true,ite_false,Nat.zero_add,← hStop] using
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,finalStart,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2,
        fun a hF hC hM _=>basePrefix s ctx partition hpc hStart hOrder hRank a hF hC hM⟩
  | true =>
    let I := 8*node.order*node.order+5*node.order+17
    let u := runFrom (levelProgram k) A tape s I
    obtain ⟨pc,status,precision,bits,reals,nat,_,memory⟩ :=
      identity_materialisation k A tape s hpc ctx.status ctx.zero ctx.one ctx.two
    rw [hOrder] at pc status precision bits reals nat memory
    have controls : SweepControlFrame k s u := by
      refine ⟨status,precision,?_,?_⟩
      · intro r hr
        apply nat r
        dsimp only [FixedSweepNatural] at hr
        omega
      · intro r _
        exact congrFun reals r
    have uc := SweepContext.control_frame k s u p d horizontal ctx controls
    have low (i : ℕ) (hi : i<32) :
        u.naturals ⟨i,by change i<256;omega⟩=s.naturals ⟨i,by change i<256;omega⟩ := nat _ (Or.inl hi)
    have u3 : u.naturals 3=s.naturals 3 := nat 3 (Or.inl (by change (3:ℕ)<32;decide))
    have u4 : u.naturals 4=s.naturals 4 := nat 4 (Or.inl (by change (4:ℕ)<32;decide))
    have u8 : u.naturals 8=s.naturals 8 := nat 8 (Or.inl (by change (8:ℕ)<32;decide))
    have identityLive (i : SweepBuffer) (a : ℕ) (ha : InSweepBuffer d.buffers d.n i a) :
        u.memory a=s.memory a := by
      have outside := layout.kernel.basis i a ha
      have hm : node.order ≤ d.n := by
        have h:=(MarkerPartition.parent_bound s.memory d.n d.markers pre rest node partition).2
        omega
      have hsq:=Nat.mul_le_mul hm hm
      have smallOutside : a<d.localBasis ∨ d.localBasis+2*node.order*node.order ≤ a := by
        rcases outside with h|h
        · exact Or.inl h
        · right;nlinarith
      have mem := memory a
      change u.memory a=identityMemory s.memory (s.naturals 15) node.order
        (s.reals 8) (s.reals 9) a at mem
      rw [ctx.localBasis] at mem
      exact mem.trans (identityMemory_outside s.memory d.localBasis node.order _ _ _ smallOutside)
    have identityPrefix (a : ℕ) (ha : a<d.localBasis) : u.memory a=s.memory a := by
      have mem:=memory a
      change u.memory a=identityMemory s.memory (s.naturals 15) node.order (s.reals 8) (s.reals 9) a at mem
      rw [ctx.localBasis] at mem
      exact mem.trans (identityMemory_outside s.memory d.localBasis node.order _ _ _ (Or.inl ha))
    have part : MarkerPartition u.memory d.n d.markers (pre++node::rest) := by
      apply MarkerPartition.memory_frame s.memory u.memory d.n d.markers (pre++node::rest) partition
      intro j hj
      exact identityLive .markers (d.markers+j)
        (by change d.markers ≤ d.markers+j ∧ d.markers+j<d.markers+(d.n+1);omega)
    have start : u.naturals 3=(pre.map BlockNode.order).sum := (low 3 (by decide)).trans hStart
    have stop : u.naturals 4=u.naturals 3+node.order := by
      rw [u4,u3];exact hStop
    have order : u.naturals 5=node.order := (low 5 (by decide)).trans hOrder
    have r : u.naturals 6=rank.val := (low 6 (by decide)).trans hRank
    obtain ⟨fpc,fs,fp,fb,fstart,fcount,fused,fframe,fpartition,foutside⟩ :=
      baseCase u uc part pc start stop order r
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have time : readyBodySteps node.order rank.val true=
        I+((20*node.order+4)*node.order+19+rankReturnSteps node.order rank.val) := by
      simp only [readyBodySteps,Bool.true_eq,ite_true]
      dsimp only [I]
      omega
    rw [time,Operational.runFrom_add]
    refine ⟨fpc,fs,fp.trans precision,fb.trans bits,?_,?_,fused.trans (low 7 (by decide)),
      SweepControlFrame.trans k s u _ controls fframe,fpartition,?_,?_⟩
    · exact fstart.trans ((congrArg (fun x=>x+node.order) u3).trans hStop.symm)
    · exact fcount.trans (congrArg (fun x=>x+(if 0<rank.val ∧ rank.val<node.order then 1 else 0)) u8)
    · intro i hf hc hm a ha
      exact (foutside i hf hc hm a ha).trans (identityLive i a ha)
    · intro a hf hc hm hl
      exact (basePrefix u uc part pc start order r a hf hc hm).trans (identityPrefix a hl)

end SchurFormal.BFSLevelVM
