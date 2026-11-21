module
public import Schur.MainProgram
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem main_blocks_disjoint (i j:Fin 11) (hij:i≠j)
    (a:Fin ((mainSources i).extraLabels+1)) (b:Fin ((mainSources j).extraLabels+1)):
    (mainBlock i).labels a≠(mainBlock j).labels b:=by
  intro he
  have hv:=congrArg Fin.val he
  exact family_blocks_disjoint mainSources i j hij a b hv

theorem main_prefix_disjoint_0:
    ∀(block:FiniteBlock mainShape),block∈[] → ∀a b,block.labels a≠(mainBlock 0).labels b:=by
  simp

@[expose] noncomputable def mainEmbedding_0:SubroutineEmbedding (mainSources 0) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [] [mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 0) (main_block_constants 0) main_prefix_disjoint_0

theorem main_return_code_0:
    mainProgram.code ((mainBlock 0).labels (mainBlock 0).returnLabel)=
      .jump (mainBlock 0).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 0).labels (mainBlock 0).returnLabel)=
    .jump (mainBlock 0).continuation
  rw [show mainBlocks=[]++mainBlock 0::[mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [] [mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 0) main_prefix_disjoint_0

theorem main_prefix_disjoint_1:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0] → ∀a b,block.labels a≠(mainBlock 1).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_1:SubroutineEmbedding (mainSources 1) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0] [mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 1) (main_block_constants 1) main_prefix_disjoint_1

theorem main_return_code_1:
    mainProgram.code ((mainBlock 1).labels (mainBlock 1).returnLabel)=
      .jump (mainBlock 1).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 1).labels (mainBlock 1).returnLabel)=
    .jump (mainBlock 1).continuation
  rw [show mainBlocks=[mainBlock 0]++mainBlock 1::[mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0] [mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 1) main_prefix_disjoint_1

theorem main_prefix_disjoint_2:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1] → ∀a b,block.labels a≠(mainBlock 2).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_2:SubroutineEmbedding (mainSources 2) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1] [mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 2) (main_block_constants 2) main_prefix_disjoint_2

theorem main_return_code_2:
    mainProgram.code ((mainBlock 2).labels (mainBlock 2).returnLabel)=
      .jump (mainBlock 2).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 2).labels (mainBlock 2).returnLabel)=
    .jump (mainBlock 2).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1]++mainBlock 2::[mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1] [mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 2) main_prefix_disjoint_2

theorem main_prefix_disjoint_3:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2] → ∀a b,block.labels a≠(mainBlock 3).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_3:SubroutineEmbedding (mainSources 3) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2] [mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 3) (main_block_constants 3) main_prefix_disjoint_3

theorem main_return_code_3:
    mainProgram.code ((mainBlock 3).labels (mainBlock 3).returnLabel)=
      .jump (mainBlock 3).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 3).labels (mainBlock 3).returnLabel)=
    .jump (mainBlock 3).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2]++mainBlock 3::[mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2] [mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 3) main_prefix_disjoint_3

theorem main_prefix_disjoint_4:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3] → ∀a b,block.labels a≠(mainBlock 4).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_4:SubroutineEmbedding (mainSources 4) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3] [mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 4) (main_block_constants 4) main_prefix_disjoint_4

theorem main_return_code_4:
    mainProgram.code ((mainBlock 4).labels (mainBlock 4).returnLabel)=
      .jump (mainBlock 4).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 4).labels (mainBlock 4).returnLabel)=
    .jump (mainBlock 4).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3]++mainBlock 4::[mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3] [mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 4) main_prefix_disjoint_4

theorem main_prefix_disjoint_5:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4] → ∀a b,block.labels a≠(mainBlock 5).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_5:SubroutineEmbedding (mainSources 5) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4] [mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 5) (main_block_constants 5) main_prefix_disjoint_5

theorem main_return_code_5:
    mainProgram.code ((mainBlock 5).labels (mainBlock 5).returnLabel)=
      .jump (mainBlock 5).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 5).labels (mainBlock 5).returnLabel)=
    .jump (mainBlock 5).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4]++mainBlock 5::[mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4] [mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 5) main_prefix_disjoint_5

theorem main_prefix_disjoint_6:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5] → ∀a b,block.labels a≠(mainBlock 6).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_6:SubroutineEmbedding (mainSources 6) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5] [mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 6) (main_block_constants 6) main_prefix_disjoint_6

theorem main_return_code_6:
    mainProgram.code ((mainBlock 6).labels (mainBlock 6).returnLabel)=
      .jump (mainBlock 6).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 6).labels (mainBlock 6).returnLabel)=
    .jump (mainBlock 6).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5]++mainBlock 6::[mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5] [mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 6) main_prefix_disjoint_6

theorem main_prefix_disjoint_7:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6] → ∀a b,block.labels a≠(mainBlock 7).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_7:SubroutineEmbedding (mainSources 7) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6] [mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 7) (main_block_constants 7) main_prefix_disjoint_7

theorem main_return_code_7:
    mainProgram.code ((mainBlock 7).labels (mainBlock 7).returnLabel)=
      .jump (mainBlock 7).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 7).labels (mainBlock 7).returnLabel)=
    .jump (mainBlock 7).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6]++mainBlock 7::[mainBlock 8,mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6] [mainBlock 8,mainBlock 9,mainBlock 10] (mainBlock 7) main_prefix_disjoint_7

theorem main_prefix_disjoint_8:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7] → ∀a b,block.labels a≠(mainBlock 8).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_8:SubroutineEmbedding (mainSources 8) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7] [mainBlock 9,mainBlock 10] (mainBlock 8) (main_block_constants 8) main_prefix_disjoint_8

theorem main_return_code_8:
    mainProgram.code ((mainBlock 8).labels (mainBlock 8).returnLabel)=
      .jump (mainBlock 8).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 8).labels (mainBlock 8).returnLabel)=
    .jump (mainBlock 8).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7]++mainBlock 8::[mainBlock 9,mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7] [mainBlock 9,mainBlock 10] (mainBlock 8) main_prefix_disjoint_8

theorem main_prefix_disjoint_9:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8] → ∀a b,block.labels a≠(mainBlock 9).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_9:SubroutineEmbedding (mainSources 9) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8] [mainBlock 10] (mainBlock 9) (main_block_constants 9) main_prefix_disjoint_9

theorem main_return_code_9:
    mainProgram.code ((mainBlock 9).labels (mainBlock 9).returnLabel)=
      .jump (mainBlock 9).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 9).labels (mainBlock 9).returnLabel)=
    .jump (mainBlock 9).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8]++mainBlock 9::[mainBlock 10] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8] [mainBlock 10] (mainBlock 9) main_prefix_disjoint_9

theorem main_prefix_disjoint_10:
    ∀(block:FiniteBlock mainShape),block∈[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9] → ∀a b,block.labels a≠(mainBlock 10).labels b:=by
  intro block hb a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact main_blocks_disjoint _ _ (by decide) _ _

@[expose] noncomputable def mainEmbedding_10:SubroutineEmbedding (mainSources 10) mainProgram:=
  @finiteBlockEmbedding mainShape (familyConstants mainSources) mainFallback
    [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9] [] (mainBlock 10) (main_block_constants 10) main_prefix_disjoint_10

theorem main_return_code_10:
    mainProgram.code ((mainBlock 10).labels (mainBlock 10).returnLabel)=
      .jump (mainBlock 10).continuation:=by
  change linkedCode mainFallback mainBlocks ((mainBlock 10).labels (mainBlock 10).returnLabel)=
    .jump (mainBlock 10).continuation
  rw [show mainBlocks=[mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9]++mainBlock 10::[] from rfl]
  exact linkedCode_return mainFallback [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9] [] (mainBlock 10) main_prefix_disjoint_10

theorem main_control_code (pc:Fin (mainShape.extraLabels+1)) (hpc:pc.val<1024):
    mainProgram.code pc=mainFallback pc:=by
  apply SchurFormal.NativeControl.Compiler.linkedCode_fallback
  intro block hb a he
  simp only [mainBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have hv:=congrArg Fin.val he
    change familyLabelStart mainSources _+a.val=pc.val at hv
    unfold familyLabelStart at hv
    omega

end SchurFormal.MainVM
