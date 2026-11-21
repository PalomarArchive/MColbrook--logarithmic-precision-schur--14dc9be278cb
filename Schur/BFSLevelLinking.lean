module
public import Schur.BFSLevelLayout
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] def LevelDisjoint (k : LocalSplitKernel)
    (a b : FiniteBlock (levelShape k)) : Prop := ∀i j,a.labels i≠b.labels j

theorem levelBlocks_pairwise (k : LocalSplitKernel) :
    (levelBlocks k).Pairwise (LevelDisjoint k) := by
  have h17 : [numericalBlock k].Pairwise (LevelDisjoint k) := by simp
  have h16 : [multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl
      · exact labelOffset_ne 1000 1200
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200; decide)
    · exact h17
  have h15 : [multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl
      · exact labelOffset_ne 900 1000
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 900 1200
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200; decide)
    · exact h16
  have h14 : [multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl
      · exact labelOffset_ne 800 900
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 800 1000
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 800 1200
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200; decide)
    · exact h15
  have h13 : [guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl
      · exact labelOffset_ne 760 800
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 760 900
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 760 1000
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 760 1200
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200; decide)
    · exact h14
  have h12 : [guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 740 760
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 740 800
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 740 900
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 740 1000
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 740 1200
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200; decide)
    · exact h13
  have h11 : [guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 720 740
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 720 760
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 720 800
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 720 900
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 720 1000
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 720 1200
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200; decide)
    · exact h12
  have h10 : [guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 700 720
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 700 740
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 700 760
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 700 800
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 700 900
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 700 1000
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 700 1200
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200; decide)
    · exact h11
  have h9 : [adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 540 700
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 540 720
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 540 740
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 540 760
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 540 800
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 540 900
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 540 1000
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 540 1200
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200; decide)
    · exact h10
  have h8 : [maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 480 540
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 480 700
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 480 720
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 480 740
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 480 760
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 480 800
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 480 900
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 480 1000
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 480 1200
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200; decide)
    · exact h9
  have h7 : [identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 460 480
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 460 540
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 460 700
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 460 720
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 460 740
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 460 760
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 460 800
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 460 900
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 460 1000
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 460 1200
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200; decide)
    · exact h8
  have h6 : [identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 440 460
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 440 480
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 440 540
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 440 700
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 440 720
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 440 740
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 440 760
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 440 800
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 440 900
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 440 1000
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 440 1200
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200; decide)
    · exact h7
  have h5 : [markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 430 440
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 440; decide)
      · exact labelOffset_ne 430 460
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 430 480
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 430 540
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 430 700
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 430 720
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 430 740
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 430 760
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 430 800
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 430 900
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 430 1000
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 430 1200
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1200; decide)
    · exact h6
  have h4 : [endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 400 430
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 430; decide)
      · exact labelOffset_ne 400 440
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 440; decide)
      · exact labelOffset_ne 400 460
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 400 480
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 400 540
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 400 700
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 400 720
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 400 740
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 400 760
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 400 800
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 400 900
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 400 1000
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 400 1200
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 1200; decide)
    · exact h5
  have h3 : [midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 380 400
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 400; decide)
      · exact labelOffset_ne 380 430
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 430; decide)
      · exact labelOffset_ne 380 440
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 440; decide)
      · exact labelOffset_ne 380 460
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 380 480
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 380 540
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 380 700
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 380 720
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 380 740
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 380 760
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 380 800
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 380 900
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 380 1000
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 380 1200
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 1200; decide)
    · exact h4
  have h2 : [copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 330 380
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 380; decide)
      · exact labelOffset_ne 330 400
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 400; decide)
      · exact labelOffset_ne 330 430
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 430; decide)
      · exact labelOffset_ne 330 440
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 440; decide)
      · exact labelOffset_ne 330 460
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 330 480
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 330 540
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 330 700
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 330 720
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 330 740
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 330 760
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 330 800
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 330 900
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 330 1000
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 330 1200
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 1200; decide)
    · exact h3
  have h1 : [boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 300 330
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 330; decide)
      · exact labelOffset_ne 300 380
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 380; decide)
      · exact labelOffset_ne 300 400
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 400; decide)
      · exact labelOffset_ne 300 430
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 430; decide)
      · exact labelOffset_ne 300 440
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 440; decide)
      · exact labelOffset_ne 300 460
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 300 480
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 300 540
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 300 700
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 300 720
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 300 740
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 300 760
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 300 800
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 300 900
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 300 1000
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 300 1200
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 1200; decide)
    · exact h2
  have h0 : [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k].Pairwise (LevelDisjoint k) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact labelOffset_ne 200 300
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (300+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 300; decide)
      · exact labelOffset_ne 200 330
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (330+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 330; decide)
      · exact labelOffset_ne 200 380
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (380+7 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 380; decide)
      · exact labelOffset_ne 200 400
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (400+16 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 400; decide)
      · exact labelOffset_ne 200 430
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (430+4 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 430; decide)
      · exact labelOffset_ne 200 440
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (440+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 440; decide)
      · exact labelOffset_ne 200 460
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (460+11 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 460; decide)
      · exact labelOffset_ne 200 480
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (480+51 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 480; decide)
      · exact labelOffset_ne 200 540
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (540+41 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 540; decide)
      · exact labelOffset_ne 200 700
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (700+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 700; decide)
      · exact labelOffset_ne 200 720
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (720+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 720; decide)
      · exact labelOffset_ne 200 740
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (740+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 740; decide)
      · exact labelOffset_ne 200 760
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (760+13 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 760; decide)
      · exact labelOffset_ne 200 800
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (800+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 800; decide)
      · exact labelOffset_ne 200 900
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (900+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 900; decide)
      · exact labelOffset_ne 200 1000
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1000+81 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 1000; decide)
      · exact labelOffset_ne 200 1200
          (by change (200+91 : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (1200+(k.program.extraLabels+1) : ℕ) ≤ 1200+k.program.extraLabels+1; omega)
          (by change (200+91 : ℕ) ≤ 1200; decide)
    · exact h1
  exact h0

theorem level_prefix_disjoint (k : LocalSplitKernel)
    (before after : List (FiniteBlock (levelShape k))) (b : FiniteBlock (levelShape k))
    (heq : levelBlocks k=before++b::after) :
    ∀a∈before,∀i j,a.labels i≠b.labels j := by
  have h := levelBlocks_pairwise k
  rw [heq] at h
  have hc := (List.pairwise_append.mp h).2.2
  intro a ha i j
  exact hc a ha b (by simp) i j

theorem numerical_constants (k : LocalSplitKernel) (i : Fin k.program.literals) :
    levelConstants k ((numericalBlock k).literals i)=k.program.constants i := by
  simp [levelConstants,numericalBlock,labelOffset]

@[expose] def initializationEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding BFSInitializationVM.initializationProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [] [boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (initializationBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [] [boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (initializationBlock k) rfl)

@[expose] def boundaryEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding BoundaryScanVM.boundaryScanProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k] [copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (boundaryBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k] [copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (boundaryBlock k) rfl)

@[expose] def copyEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding CopyVM.copyProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k] [midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (copyBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k] [midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (copyBlock k) rfl)

@[expose] def midpointEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding CellMidpointVM.midpointProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k] [endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (midpointBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k] [endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (midpointBlock k) rfl)

@[expose] def endpointEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding CellEndpointVM.endpointProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k] [markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (endpointBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k] [markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (endpointBlock k) rfl)

@[expose] def markerEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MarkerStoreVM.markerProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k] [identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (markerBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k] [identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (markerBlock k) rfl)

@[expose] def identityFillEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding FillVM.fillProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k] [identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (identityFillBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k] [identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (identityFillBlock k) rfl)

@[expose] def identityDiagonalEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding StridedFillVM.stridedFillProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k] [maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (identityDiagonalBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k] [maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (identityDiagonalBlock k) rfl)

@[expose] def maskEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MaskVM.maskProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k] [adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (maskBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k] [adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (maskBlock k) rfl)

@[expose] def adjointEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding AdjointVM.adjointProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k] [guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (adjointBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k] [guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (adjointBlock k) rfl)

@[expose] def guardYEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MagnitudeScanVM.scanProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k] [guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardYBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k] [guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardYBlock k) rfl)

@[expose] def guardQEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MagnitudeScanVM.scanProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k] [guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardQBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k] [guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardQBlock k) rfl)

@[expose] def guardLeftEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MagnitudeScanVM.scanProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k] [guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardLeftBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k] [guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardLeftBlock k) rfl)

@[expose] def guardRawEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MagnitudeScanVM.scanProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k] [multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardRawBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k] [multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardRawBlock k) rfl)

@[expose] def multiplyQEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MultiplyVM.multiplyProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k] [multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (multiplyQBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k] [multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (multiplyQBlock k) rfl)

@[expose] def multiplyLeftEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MultiplyVM.multiplyProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k] [multiplyRawBlock k,numericalBlock k] (multiplyLeftBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k] [multiplyRawBlock k,numericalBlock k] (multiplyLeftBlock k) rfl)

@[expose] def multiplyRawEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding MultiplyVM.multiplyProgram (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k] [numericalBlock k] (multiplyRawBlock k)
    (by intro i; fin_cases i <;> rfl)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k] [numericalBlock k] (multiplyRawBlock k) rfl)

@[expose] def numericalEmbedding (k : LocalSplitKernel) :
    SubroutineEmbedding k.program (levelProgram k) := by
  exact @finiteBlockEmbedding (levelShape k) (levelConstants k) (levelFallback k)
    [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k] [] (numericalBlock k)
    (numerical_constants k)
    (level_prefix_disjoint k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k] [] (numericalBlock k) rfl)

theorem level_return_code (k : LocalSplitKernel)
    (before after : List (FiniteBlock (levelShape k))) (b : FiniteBlock (levelShape k))
    (heq : levelBlocks k=before++b::after) :
    (levelProgram k).code (b.labels b.returnLabel)=.jump b.continuation := by
  change linkedCode (levelFallback k) (levelBlocks k) (b.labels b.returnLabel)=_
  rw [heq]
  exact linkedCode_return (levelFallback k) before after b (level_prefix_disjoint k before after b heq)
end SchurFormal.BFSLevelVM
