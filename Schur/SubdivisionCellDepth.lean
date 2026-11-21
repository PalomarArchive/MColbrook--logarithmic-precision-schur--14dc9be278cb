module
public import Schur.CellAlternation
public import Schur.SubdivisionPartition
public section
namespace SchurFormal.SubdivisionValue
open CellSubdivision
set_option backward.isDefEq.respectTransparency false

@[expose] def CellDepth (root : Cell) (level : ℕ) (nodes : List BlockNode) : Prop :=
  ∀ node ∈ nodes,1 < node.order →
    ∃ choices : ℕ→Bool,node.cell=levelPath root choices level

theorem splitChildren_order_cell (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (child : BlockNode)
    (hchild : child ∈ splitChildren node horizontal rank) :
    child.order ≤ node.order ∧ ∃ lower,child.cell=node.cell.bisect horizontal lower := by
  unfold splitChildren at hchild
  split_ifs at hchild with h0 hm
  · simp only [List.mem_singleton] at hchild
    subst child
    exact ⟨le_rfl,⟨false,rfl⟩⟩
  · simp only [List.mem_singleton] at hchild
    subst child
    exact ⟨le_rfl,⟨true,rfl⟩⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hchild
    rcases hchild with h|h
    · subst child
      exact ⟨Nat.le_of_lt_succ rank.isLt,⟨true,rfl⟩⟩
    · subst child
      exact ⟨Nat.sub_le _ _,⟨false,rfl⟩⟩

theorem splitChildren_cellDepth (root : Cell) (level : ℕ) (node : BlockNode)
    (rank : Fin (node.order+1))
    (hnode : 1 < node.order → ∃ choices,node.cell=levelPath root choices level) :
    CellDepth root (level+1) (splitChildren node (levelHorizontal level) rank) := by
  intro child hchild hlarge
  obtain ⟨hsize,lower,hcell⟩ := splitChildren_order_cell node _ rank child hchild
  obtain ⟨choices,hpath⟩ := hnode (lt_of_lt_of_le hlarge hsize)
  exact ⟨Function.update choices level lower,
    hcell.trans (by rw [hpath,levelPath_extend])⟩

theorem processBlocks_some_cellDepth {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (S : Matrix (Fin n) (Fin n) ℂ) (root : Cell) (level : ℕ)
    (nodes : List BlockNode) (offset start used : ℕ) (result : List FrameData×ℕ×ℕ)
    (hdepth : CellDepth root level nodes)
    (h : processBlocks tape p (levelHorizontal level) S nodes offset start used=some result) :
    CellDepth root (level+1) (result.1.flatMap FrameData.children) := by
  induction nodes generalizing offset start used result with
  | nil =>
    rw [processBlocks] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst result
      simp [CellDepth]
  | cons node rest ih =>
    have hrest : CellDepth root level rest := fun child hc => hdepth child (by simp [hc])
    rw [processBlocks] at h
    split_ifs at h with hn0 hn1
    · simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨tail,hTail,hout⟩ := h
      subst result
      have ht := ih (offset:=offset+node.order) (start:=start) (used:=used)
        (result:=tail) hrest hTail
      intro child hc hlarge
      simp only [List.flatMap_cons,List.mem_append,List.mem_singleton] at hc
      rcases hc with hhead|htail
      · subst child
        omega
      · exact ht child htail hlarge
    · simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨C,hC,localResult,hLocal,tail,hTail,hout⟩ := h
      subst result
      have ht := ih (offset:=offset+node.order) (start:=localResult.nextBit) (used:=localResult.nextEntry)
        (result:=tail) hrest hTail
      have hc := splitChildren_cellDepth root level node localResult.rank
        (hdepth node (by simp))
      intro child hchild hlarge
      simp only [List.flatMap_cons,List.mem_append] at hchild
      rcases hchild with hhead|htail
      · exact hc child hhead hlarge
      · exact ht child htail hlarge

theorem levelValue_some_cellDepth {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (root : Cell) (level : ℕ) (s t : State n)
    (hdepth : CellDepth root level s.nodes)
    (h : levelValue tape p (levelHorizontal level) s=some t) :
    CellDepth root (level+1) t.nodes := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  obtain ⟨work,hw,Y,hY,Q,hQ,left,hleft,raw,hraw,hout⟩ := h
  subst t
  exact processBlocks_some_cellDepth tape p s.S root level s.nodes 0 s.usedBits s.usedEntries
    work hdepth hw

theorem cellDepth_allScalar {n : ℕ} (alphaX alphaY : ℝ) (H : ℕ) (nodes : List BlockNode)
    (hpos : PositiveNodes nodes) (hdepth : CellDepth (rootCell alphaX alphaY) (2*H) nodes)
    (lam : Fin n→ℂ) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ i j,i≠j → g ≤ ‖lam i-lam j‖) (hsize : 8/(2:ℝ)^H ≤ g/4)
    (hlabels : ∀ node ∈ nodes,∃ k : Fin node.order→Fin n,Function.Injective k ∧
      ∀ j,node.cell.contains (lam (k j))) : allScalar nodes=true := by
  apply (allScalar_iff nodes).mpr
  intro node hn
  by_contra hne
  have hlarge : 1 < node.order := by have hp := hpos node hn; omega
  obtain ⟨choices,hpath⟩ := hdepth node hn hlarge
  obtain ⟨k,hk,hinside⟩ := hlabels node hn
  have hm := levelPath_surviving_scalar alphaX alphaY choices H lam k hk g hg hgap
    (by intro j; rw [← hpath]; exact hinside j) hsize
  omega

theorem initialState_cellDepth {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (alphaX alphaY : ℝ) (start used : ℕ) :
    CellDepth (rootCell alphaX alphaY) 0 (initialState M0 alphaX alphaY start used).nodes := by
  intro node hn _
  simp only [initialState,List.mem_singleton] at hn
  subst node
  exact ⟨fun _ => false,rfl⟩

end SchurFormal.SubdivisionValue
