module
public import Schur.FrameAssemblyValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem rowBlockStart_below (nodes : List BlockNode) (offset i : ℕ) (hi : i < offset) :
    rowBlockStart nodes offset i=none := by
  induction nodes generalizing offset with
  | nil => rfl
  | cons node rest ih =>
    rw [rowBlockStart,ite_eq_right (by omega)]
    exact ih (offset+node.order) (by omega)

theorem rowBlockStart_above (nodes : List BlockNode) (offset i : ℕ)
    (hi : offset+(nodes.map BlockNode.order).sum ≤ i) :
    rowBlockStart nodes offset i=none := by
  induction nodes generalizing offset with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.map_cons,List.sum_cons] at hi
    rw [rowBlockStart,ite_eq_right (by omega)]
    exact ih (offset+node.order) (by omega)

theorem rowBlockStart_exists (nodes : List BlockNode) (offset i : ℕ)
    (hlo : offset ≤ i) (hhi : i < offset+(nodes.map BlockNode.order).sum) :
    ∃ start,rowBlockStart nodes offset i=some start := by
  induction nodes generalizing offset with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.add_zero] at hhi; omega
  | cons node rest ih =>
    simp only [List.map_cons,List.sum_cons] at hhi
    by_cases hmem : offset ≤ i ∧ i < offset+node.order
    · exact ⟨offset,by rw [rowBlockStart,ite_eq_left hmem]⟩
    · rw [rowBlockStart,ite_eq_right hmem]
      exact ih (offset+node.order) (by omega) (by omega)

theorem rowBlockStart_shift (nodes : List BlockNode) (offset i shift : ℕ) :
    rowBlockStart nodes (offset+shift) (i+shift)=
      (rowBlockStart nodes offset i).map (fun start => start+shift) := by
  induction nodes generalizing offset with
  | nil => rfl
  | cons node rest ih =>
    rw [rowBlockStart,rowBlockStart]
    have hmem : (offset+shift ≤ i+shift ∧ i+shift < offset+shift+node.order) ↔
        (offset ≤ i ∧ i < offset+node.order) := by omega
    by_cases hin : offset ≤ i ∧ i < offset+node.order
    · rw [ite_eq_left (hmem.mpr hin),ite_eq_left hin]
      rfl
    · rw [ite_eq_right (mt hmem.mp hin),ite_eq_right hin]
      rw [show offset+shift+node.order=offset+node.order+shift by omega]
      exact ih (offset+node.order)

theorem rowBlockStart_append (nodes rest : List BlockNode) (offset i : ℕ) :
    rowBlockStart (nodes++rest) offset i=
      match rowBlockStart nodes offset i with
      | some start => some start
      | none => rowBlockStart rest (offset+(nodes.map BlockNode.order).sum) i := by
  induction nodes generalizing offset with
  | nil => simp [rowBlockStart]
  | cons node tail ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons]
    rw [rowBlockStart,rowBlockStart]
    by_cases hin : offset ≤ i ∧ i < offset+node.order
    · simp only [ite_eq_left hin]
    · simp only [ite_eq_right hin]
      simpa only [Nat.add_assoc] using ih (offset+node.order)

theorem rowBlockStart_append_inside (nodes rest : List BlockNode) (offset i : ℕ)
    (hlo : offset ≤ i) (hhi : i < offset+(nodes.map BlockNode.order).sum) :
    rowBlockStart (nodes++rest) offset i=rowBlockStart nodes offset i := by
  obtain ⟨start,hs⟩ := rowBlockStart_exists nodes offset i hlo hhi
  rw [rowBlockStart_append,hs]

theorem rowBlockStart_append_after (nodes rest : List BlockNode) (offset i : ℕ)
    (hi : offset+(nodes.map BlockNode.order).sum ≤ i) :
    rowBlockStart (nodes++rest) offset i=
      rowBlockStart rest (offset+(nodes.map BlockNode.order).sum) i := by
  rw [rowBlockStart_append,rowBlockStart_above nodes offset i hi]

theorem maskedValue_eq_entryMask {n : ℕ} (nodes : List BlockNode)
    (hsum : (nodes.map BlockNode.order).sum=n) (A : Matrix (Fin n) (Fin n) ℂ) :
    maskedValue nodes A=entryMask
      (fun i j => match rowBlockStart nodes 0 i.val with
        | some start => decide (start ≤ j.val)
        | none => false) A := by
  ext i j
  obtain ⟨start,hs⟩ := rowBlockStart_exists nodes 0 i.val (Nat.zero_le _) (by simp [hsum])
  simp only [maskedValue,entryMask,hs]
  by_cases hji : j.val < start
  · simp [hji,show ¬start ≤ j.val by omega]
  · simp [hji,show start ≤ j.val by omega]


theorem rowBlockStart_some_bounds (nodes : List BlockNode) (offset i start : ℕ)
    (h : rowBlockStart nodes offset i=some start) : offset ≤ start ∧ start ≤ i := by
  induction nodes generalizing offset with
  | nil => simp [rowBlockStart] at h
  | cons node rest ih =>
    rw [rowBlockStart] at h
    split_ifs at h with hin
    · have he := Option.some.inj h
      omega
    · obtain ⟨hlo,hhi⟩ := ih (offset+node.order) h
      omega

@[expose] def ValidFrameChildren (frames : List FrameData) : Prop :=
  ∀ frame ∈ frames,(frame.children.map BlockNode.order).sum=frame.oldNode.order

theorem processBlocks_some_validChildren {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes : List BlockNode) (offset start used : ℕ) (result : List FrameData×ℕ×ℕ)
    (h : processBlocks tape p horizontal S nodes offset start used=some result) :
    ValidFrameChildren result.1 := by
  induction nodes generalizing offset start used result with
  | nil =>
    rw [processBlocks] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst result
      simp [ValidFrameChildren]
  | cons node rest ih =>
    rw [processBlocks] at h
    split_ifs at h with hn0 hn1
    · simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨tail,hTail,hout⟩ := h
      subst result
      intro frame hframe
      rcases List.mem_cons.mp hframe with hhead|htail
      · subst frame
        simp
      · exact ih (offset:=offset+node.order) (start:=start) (used:=used)
          (result:=tail) hTail frame htail
    · simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨C,hC,localResult,hLocal,tail,hTail,hout⟩ := h
      subst result
      intro frame hframe
      rcases List.mem_cons.mp hframe with hhead|htail
      · subst frame
        exact splitChildren_sum node horizontal localResult.rank
      · exact ih (offset:=offset+node.order) (start:=localResult.nextBit)
          (used:=localResult.nextEntry) (result:=tail) hTail frame htail

theorem rowBlockStart_flatMap_at {offset : ℕ} {frames : List FrameData}
    (hp : Placed offset frames) (hv : ValidFrameChildren frames) :
    ∀ (i : Fin frames.length) (r : ℕ) (hr : r < frameSize frames i),
      rowBlockStart (frames.flatMap FrameData.children) offset ((frames.get i).start+r)=
        (rowBlockStart (frames.get i).children 0 r).map
          (fun start => (frames.get i).start+start) := by
  induction hp with
  | nil offset => intro i; exact Fin.elim0 i
  | @cons offset frame rest hs ht ih =>
    have hsum := hv frame (by simp)
    have hvrest : ValidFrameChildren rest := fun f hf => hv f (by simp [hf])
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro r hr
      simp only [frameSize,List.get_cons_zero] at hr ⊢
      rw [List.flatMap_cons,rowBlockStart_append_inside frame.children
        (rest.flatMap FrameData.children) offset (frame.start+r)
          (by omega) (by rw [hsum]; omega)]
      subst offset
      simpa only [Nat.zero_add,Nat.add_zero,Nat.add_comm] using
        rowBlockStart_shift frame.children 0 r frame.start
    · intro r hr
      have hget : (frame::rest).get i.succ=rest.get i := rfl
      simp only [frameSize,hget] at hr ⊢
      have hlo := Placed_start_le ht (rest.get i) (List.get_mem rest i)
      rw [List.flatMap_cons,rowBlockStart_append_after frame.children
        (rest.flatMap FrameData.children) offset ((rest.get i).start+r) (by rw [hsum]; omega),hsum]
      exact ih hvrest i r hr

theorem maskedValue_local_block {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin frames.length) :
    (maskedValue (frames.flatMap FrameData.children) A).submatrix
      (fun r => frameIndexEquiv frames hsum ⟨i,r⟩)
      (fun c => frameIndexEquiv frames hsum ⟨i,c⟩)=
      maskedValue (frames.get i).children (A.submatrix
        (fun r => frameIndexEquiv frames hsum ⟨i,r⟩)
        (fun c => frameIndexEquiv frames hsum ⟨i,c⟩)) := by
  ext r c
  have hvr := hv (frames.get i) (List.get_mem frames i)
  have hrow := rowBlockStart_flatMap_at hp hv i r.val r.isLt
  obtain ⟨start,hstart⟩ := rowBlockStart_exists (frames.get i).children 0 r.val
    (Nat.zero_le _) (by simpa only [Nat.zero_add,hvr,frameSize] using r.isLt)
  have hi := frameIndexEquiv_val frames hsum hp ⟨i,r⟩
  have hj := frameIndexEquiv_val frames hsum hp ⟨i,c⟩
  simp only [Matrix.submatrix_apply,maskedValue,hi,hj,hrow,hstart,Option.map_some]
  by_cases hcol : c.val < start
  · simp [hcol]
  · simp [hcol]

end SchurFormal.SubdivisionValue
