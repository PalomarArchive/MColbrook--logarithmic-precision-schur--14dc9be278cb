module
public import Schur.LocalSplitValue
public section
namespace SchurFormal.SubdivisionValue
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open ActualSignIteration CellSubdivision

structure Controls where
  b : ℕ
  newtonCount : ℕ
  seriesCount : ℕ
  ell : ℕ
  wordWidth : ℕ
  entryCap : ℕ
  magnitude : ℝ

@[expose] def blockEmbedding (n start order : ℕ) (hbound : start+order≤n) : Fin order ↪ Fin n where
  toFun i := ⟨start+i.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have ht := congrArg Fin.val h; dsimp at ht; omega

@[expose] noncomputable def extractBlockValue {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (start order : ℕ) : Option (Matrix (Fin order) (Fin order) ℂ) :=
  if h : start+order≤n then some (S.submatrix (blockEmbedding n start order h) (blockEmbedding n start order h))
  else none

theorem extractBlockValue_eq {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (start order : ℕ) (h : start+order≤n) :
    extractBlockValue S start order =
      some (S.submatrix (blockEmbedding n start order h) (blockEmbedding n start order h)) := by
  simp only [extractBlockValue,dite_eq_left h]

structure FrameData where
  start : ℕ
  oldNode : BlockNode
  basis : Matrix (Fin oldNode.order) (Fin oldNode.order) ℂ
  children : List BlockNode

/-- All blocks at a level are extracted from the same stored matrix. -/
@[expose] noncomputable def processBlocks {cap n : ℕ}
    (tape : FairBitTape cap) (p : Controls) (horizontal : Bool)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    List BlockNode → ℕ → ℕ → ℕ → Option (List FrameData × ℕ × ℕ)
  | [], offset, start, used =>
      if offset=n then some ([],start,used) else none
  | node::rest, offset, start, used =>
      if node.order=0 then none else
      if node.order=1 then do
        let tail ← processBlocks tape p horizontal S rest (offset+node.order) start used
        some (⟨offset,node,1,[node]⟩::tail.1,tail.2.1,tail.2.2)
      else do
        let C ← extractBlockValue S offset node.order
        let localResult ← localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
          p.magnitude horizontal (node.cell.midpoint horizontal) C start used
        let tail ← processBlocks tape p horizontal S rest (offset+node.order) localResult.nextBit localResult.nextEntry
        some (⟨offset,node,localResult.basis,splitChildren node horizontal localResult.rank⟩::tail.1,tail.2.1,tail.2.2)

@[expose] noncomputable def frameEntry : List FrameData → ℕ → ℕ → ℂ
  | [], _, _ => 0
  | frame::rest, i, j =>
      if hi : frame.start ≤ i ∧ i < frame.start+frame.oldNode.order then
        if hj : frame.start ≤ j ∧ j < frame.start+frame.oldNode.order then
          frame.basis ⟨i-frame.start,by omega⟩ ⟨j-frame.start,by omega⟩
        else 0
      else frameEntry rest i j

@[expose] noncomputable def assembleFrames (n : ℕ) (frames : List FrameData) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => frameEntry frames i.val j.val

@[expose] def rowBlockStart : List BlockNode → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | node::rest, offset, i =>
      if offset ≤ i ∧ i < offset+node.order then some offset
      else rowBlockStart rest (offset+node.order) i

@[expose] noncomputable def maskedValue {n : ℕ} (nodes : List BlockNode)
    (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  match rowBlockStart nodes 0 i.val with
  | none => 0
  | some start => if j.val < start then 0 else S i j

@[expose] def allScalar (nodes : List BlockNode) : Bool :=
  nodes.all (fun node => decide (node.order=1))

theorem allScalar_iff (nodes : List BlockNode) :
    allScalar nodes=true ↔ ∀ node ∈ nodes, node.order=1 := by
  simp [allScalar,List.all_eq_true]

theorem rowBlockStart_scalar_eq (nodes : List BlockNode)
    (hall : ∀ node ∈ nodes, node.order=1) (offset i start : ℕ)
    (h : rowBlockStart nodes offset i=some start) : start=i := by
  induction nodes generalizing offset with
  | nil => simp [rowBlockStart] at h
  | cons node rest ih =>
    have hn := hall node (by simp)
    have ht : ∀ next ∈ rest, next.order=1 := fun next hm => hall next (by simp [hm])
    rw [rowBlockStart] at h
    split_ifs at h with hmem
    · have he := Option.some.inj h
      omega
    · exact ih ht (offset+node.order) h

theorem maskedValue_upperTriangular {n : ℕ} (nodes : List BlockNode)
    (S : Matrix (Fin n) (Fin n) ℂ) (hall : allScalar nodes=true)
    (i j : Fin n) (hji : j.val < i.val) : maskedValue nodes S i j=0 := by
  have hnodes := (allScalar_iff nodes).mp hall
  unfold maskedValue
  cases h : rowBlockStart nodes 0 i.val with
  | none => rfl
  | some start =>
    have hs := rowBlockStart_scalar_eq nodes hnodes 0 i.val start h
    simp only [hs,ite_eq_left hji]

structure State (n : ℕ) where
  S : Matrix (Fin n) (Fin n) ℂ
  Q : Matrix (Fin n) (Fin n) ℂ
  nodes : List BlockNode
  usedBits : ℕ
  usedEntries : ℕ

@[expose] noncomputable def levelValue {cap n : ℕ}
    (tape : FairBitTape cap) (p : Controls) (horizontal : Bool) (s : State n) :
    Option (State n) := do
  let work ← processBlocks tape p horizontal s.S s.nodes 0 s.usedBits s.usedEntries
  let children := work.1.flatMap FrameData.children
  let Y ← guardedMatrix p.magnitude (assembleFrames n work.1)
  let Q ← guardedMatrix p.magnitude (roundedMatrixMul p.b s.Q Y)
  let left ← guardedMatrix p.magnitude (roundedMatrixMul p.b Y.conjTranspose s.S)
  let raw ← guardedMatrix p.magnitude (roundedMatrixMul p.b left Y)
  some ⟨maskedValue children raw,Q,children,work.2.1,work.2.2⟩

@[expose] def levelHorizontal (level : ℕ) : Bool := decide (level%2=1)

/-- A nonscalar state at the deterministic depth cap returns exceptionally.
Early termination occurs only at a completed scalar partition. -/
@[expose] noncomputable def iterateLevels {cap n : ℕ}
    (tape : FairBitTape cap) (p : Controls) : ℕ → ℕ → State n → Option (State n)
  | 0, _, s => if allScalar s.nodes then some s else none
  | fuel+1, level, s =>
      if allScalar s.nodes then some s else do
        let next ← levelValue tape p (levelHorizontal level) s
        iterateLevels tape p fuel (level+1) next

@[expose] noncomputable def initialState {n : ℕ}
    (M0 : Matrix (Fin n) (Fin n) ℂ) (alphaX alphaY : ℝ) (start used : ℕ) : State n :=
  ⟨M0,1,[⟨n,rootCell alphaX alphaY⟩],start,used⟩

@[expose] noncomputable def runSubdivision {cap n : ℕ}
    (tape : FairBitTape cap) (p : Controls) (D : ℕ)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (alphaX alphaY : ℝ) (start used : ℕ) : Option (State n) :=
  iterateLevels tape p D 0 (initialState M0 alphaX alphaY start used)
end SchurFormal.SubdivisionValue
