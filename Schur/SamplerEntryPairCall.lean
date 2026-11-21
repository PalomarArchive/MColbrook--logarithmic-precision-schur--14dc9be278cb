module

public import Schur.SamplerEntryLinking

public section
namespace SchurFormal.SamplerEntryVM
open SchurFormal.Operational SchurFormal.SamplerWordPairVM SchurFormal.RandomWordVM

local instance entryPairLinked_reals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).realRegisters :=
  ⟨by change (32 : ℕ) ≠ 0; decide⟩

local instance entryPairLinked_literals (fallback : Fin 411 → ShapeCode entryShape) :
    NeZero (linkedProgram entryShape entryConstants fallback entryBlocks).literals :=
  ⟨by change (5 : ℕ) ≠ 0; decide⟩
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem entry_pair_call
    (fallback : Fin 411 → ShapeCode entryShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState (linkedProgram entryShape entryConstants fallback entryBlocks))
    (start m b : ℕ) (hpc : s.pc = 10) (hs : s.status = .running)
    (hm : s.naturals 3 = m) (hused : s.usedBits = start)
    (hcap : start+2*m ≤ cap) (hb : 2 ≤ b) (hmb : m ≤ b)
    (hp : s.precision = some b) :
    let t := runFrom _ A tape s (10*m+29)
    t.pc = 49 ∧ t.status = .running ∧ t.usedBits = start+2*m ∧
      t.precision = some b ∧ t.memory = s.memory ∧
      t.naturals 11 = readWord tape start m ∧
      t.naturals 12 = readWord tape (start+m) m ∧
      realValue (t.reals 2) = (readWord tape start m : ℝ)/(2 : ℝ)^m ∧
      realValue (t.reals 3) = (readWord tape (start+m) m : ℝ)/(2 : ℝ)^m ∧
      (∀ r : Fin 32, 4 ≤ r.val → t.reals r = s.reals r) ∧
      (∀ r : Fin 32, 13 ≤ r.val → t.naturals r = s.naturals r) := by
  let e := entryWordsEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have upc : u.pc = 0 := rfl
  have us : u.status = .running := hs
  have um : u.naturals 3 = m := hm
  have ubits : u.usedBits = start := hused
  have up : u.precision = some b := hp
  have he := pair_sample_return A tape u start m b upc us um ubits hcap hb hmb up
  have ha := pair_sample_active A tape u start m b upc us um ubits hcap hb hmb up
  have hrel : StateRelation e.toRegisterEmbedding u s :=
    projectState_relation _ 0 s hpc
  have hsim := runFrom_subroutine e A tape u s hrel (10*m+29)
    (fun i hi _ => ha i hi)
  have hframeR (r : Fin 32) (hr : 4 ≤ r.val) :
      (runFrom _ A tape s (10*m+29)).reals r = s.reals r := by
    apply subroutine_real_frame e A tape u s hrel (10*m+29)
      (fun i hi => ha i hi) r
    intro i hi
    have hv := congrArg Fin.val hi
    change 0+i.val=r.val at hv
    have hib : i.val < 4 := i.isLt
    omega
  have hframeN (r : Fin 32) (hr : 13 ≤ r.val) :
      (runFrom _ A tape s (10*m+29)).naturals r = s.naturals r := by
    apply subroutine_natural_frame e A tape u s hrel (10*m+29)
      (fun i hi => ha i hi) r
    intro i hi
    have hv := congrArg Fin.val hi
    change 0+i.val=r.val at hv
    have hib : i.val < 13 := i.isLt
    omega
  exact ⟨hsim.1.trans (congrArg e.labels he.1),
    hsim.2.2.2.2.2.2.trans he.2.1,
    hsim.2.2.2.2.2.1.trans he.2.2.1,
    hsim.2.2.2.2.1.trans he.2.2.2.1,
    hsim.2.2.2.1.trans he.2.2.2.2.1,
    (hsim.2.2.1 11).trans he.2.2.2.2.2.1,
    (hsim.2.2.1 12).trans he.2.2.2.2.2.2.1,
    (congrArg realValue (hsim.2.1 2)).trans he.2.2.2.2.2.2.2.1,
    (congrArg realValue (hsim.2.1 3)).trans he.2.2.2.2.2.2.2.2,
    hframeR, hframeN⟩

end SchurFormal.SamplerEntryVM
