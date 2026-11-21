module
public import Schur.SubdivisionStructure
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def PositiveNodes (nodes : List BlockNode) : Prop :=
  ∀ node ∈ nodes, 0<node.order

theorem positiveNodes_iff_map (nodes : List BlockNode) :
    PositiveNodes nodes ↔ PartitionRefinement.Positive (nodes.map BlockNode.order) := by
  constructor
  · intro h m hm
    obtain ⟨node,hn,rfl⟩ := List.mem_map.mp hm
    exact h node hn
  · intro h node hn
    exact h node.order (List.mem_map.mpr ⟨node,hn,rfl⟩)

theorem positiveNodes_append (L M : List BlockNode) :
    PositiveNodes (L++M) ↔ PositiveNodes L ∧ PositiveNodes M := by
  simp only [PositiveNodes,List.mem_append,or_imp,forall_and]

inductive Placed : ℕ → List FrameData → Prop
  | nil (offset : ℕ) : Placed offset []
  | cons {offset : ℕ} {frame : FrameData} {rest : List FrameData}
      (hs : frame.start=offset) (hr : Placed (offset+frame.oldNode.order) rest) :
      Placed offset (frame::rest)

theorem processBlocks_some_structure {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ) (nodes : List BlockNode)
    (offset start used : ℕ) (result : List FrameData × ℕ × ℕ)
    (hpos : PositiveNodes nodes)
    (h : processBlocks tape p horizontal S nodes offset start used=some result) :
    result.1.map FrameData.oldNode=nodes ∧ Placed offset result.1 ∧
      PositiveNodes (result.1.flatMap FrameData.children) ∧
      ((result.1.flatMap FrameData.children).map BlockNode.order).sum=(nodes.map BlockNode.order).sum ∧
      offset+(nodes.map BlockNode.order).sum=n := by
  induction nodes generalizing offset start used result with
  | nil =>
    rw [processBlocks] at h
    split_ifs at h with hend
    · have he := Option.some.inj h
      subst result
      exact ⟨rfl,Placed.nil offset,by simp [PositiveNodes],by simp,by simpa using hend⟩
  | cons node rest ih =>
    have hn := hpos node (by simp)
    have hrest : PositiveNodes rest := fun next hm => hpos next (by simp [hm])
    have hn0 : node.order≠0 := by omega
    rw [processBlocks,ite_eq_right hn0] at h
    by_cases hn1 : node.order=1
    · rw [ite_eq_left hn1] at h
      simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨tail,hTail,hout⟩ := h
      subst result
      obtain ⟨hOld,hPlaced,hPos,hSum,hEnd⟩ :=
        ih (offset:=offset+node.order) (start:=start) (used:=used) (result:=tail) hrest hTail
      refine ⟨?_,Placed.cons rfl hPlaced,?_,?_,?_⟩
      · simpa only [List.map_cons] using congrArg (List.cons node) hOld
      · change PositiveNodes ([node]++tail.1.flatMap FrameData.children)
        exact (positiveNodes_append _ _).mpr ⟨by intro x hx; simpa using (List.mem_singleton.mp hx) ▸ hn,hPos⟩
      · simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
          List.map_nil,List.sum_cons,List.sum_nil,add_zero,hSum]
      · simp only [List.map_cons,List.sum_cons]
        omega
    · rw [ite_eq_right hn1] at h
      simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨C,hC,localResult,hLocal,tail,hTail,hout⟩ := h
      subst result
      obtain ⟨hOld,hPlaced,hPos,hSum,hEnd⟩ :=
        ih (offset:=offset+node.order) (start:=localResult.nextBit)
          (used:=localResult.nextEntry) (result:=tail) hrest hTail
      have hchild : PositiveNodes (splitChildren node horizontal localResult.rank) :=
        (positiveNodes_iff_map _).mpr (splitChildren_positive node horizontal localResult.rank hn)
      refine ⟨?_,Placed.cons rfl hPlaced,?_,?_,?_⟩
      · simpa only [List.map_cons] using congrArg (List.cons node) hOld
      · change PositiveNodes (splitChildren node horizontal localResult.rank++tail.1.flatMap FrameData.children)
        exact (positiveNodes_append _ _).mpr ⟨hchild,hPos⟩
      · simp only [List.flatMap_cons,List.map_append,List.sum_append,hSum,
          List.map_cons,List.sum_cons]
        rw [splitChildren_sum]
      · simp only [List.map_cons,List.sum_cons]
        omega

theorem levelValue_some_partition {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (horizontal : Bool) (s t : State n) (hpos : PositiveNodes s.nodes)
    (h : levelValue tape p horizontal s=some t) :
    PositiveNodes t.nodes ∧ (t.nodes.map BlockNode.order).sum=n := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  obtain ⟨work,hw,Y,hY,Q,hQ,left,hleft,raw,hraw,hout⟩ := h
  subst t
  obtain ⟨hOld,hPlaced,hPos,hSum,hEnd⟩ :=
    processBlocks_some_structure tape p horizontal s.S s.nodes 0 s.usedBits s.usedEntries work hpos hw
  exact ⟨hPos,hSum.trans (by simpa only [zero_add] using hEnd)⟩

theorem positive_partition_allScalar_iff (nodes : List BlockNode) (n : ℕ)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n) :
    allScalar nodes=true ↔ nodes.length=n := by
  have h := PartitionRefinement.all_scalar_iff_length (nodes.map BlockNode.order) n
    ((positiveNodes_iff_map nodes).mp hpos) hsum
  rw [List.length_map] at h
  rw [allScalar_iff]
  constructor
  · intro hall
    apply h.mp
    intro m hm
    obtain ⟨node,hn,rfl⟩ := List.mem_map.mp hm
    exact hall node hn
  · intro hlen node hn
    exact (h.mpr hlen) node.order (List.mem_map.mpr ⟨node,hn,rfl⟩)

theorem iterateLevels_some_partition {cap n : ℕ} (tape : FairBitTape cap) (p : Controls)
    (fuel level : ℕ) (s t : State n) (hpos : PositiveNodes s.nodes)
    (hsum : (s.nodes.map BlockNode.order).sum=n)
    (h : iterateLevels tape p fuel level s=some t) :
    PositiveNodes t.nodes ∧ (t.nodes.map BlockNode.order).sum=n := by
  induction fuel generalizing level s t with
  | zero =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact ⟨hpos,hsum⟩
  | succ fuel ih =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact ⟨hpos,hsum⟩
    · simp only [optionDo_some_iff] at h
      obtain ⟨next,hn,ht⟩ := h
      obtain ⟨hp,hs⟩ := levelValue_some_partition tape p _ s next hpos hn
      exact ih (level+1) next t hp hs ht

theorem runSubdivision_success_partition {cap n : ℕ} (hn : 0<n)
    (tape : FairBitTape cap) (p : Controls) (D : ℕ)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (alphaX alphaY : ℝ) (start used : ℕ)
    (t : State n) (h : runSubdivision tape p D M0 alphaX alphaY start used=some t) :
    PositiveNodes t.nodes ∧ (t.nodes.map BlockNode.order).sum=n ∧ t.nodes.length=n := by
  have hp : PositiveNodes (initialState M0 alphaX alphaY start used).nodes := by
    intro node hm
    simp only [initialState,List.mem_singleton] at hm
    subst node
    exact hn
  have hs : ((initialState M0 alphaX alphaY start used).nodes.map BlockNode.order).sum=n := by
    simp [initialState]
  obtain ⟨hpos,hsum⟩ := iterateLevels_some_partition tape p D 0 _ t hp hs h
  have hall := iterateLevels_some_allScalar tape p D 0 _ t h
  exact ⟨hpos,hsum,(positive_partition_allScalar_iff t.nodes n hpos hsum).mp hall⟩
end SchurFormal.SubdivisionValue
