module
public import Schur.InitialFormationProgram
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def FormationDisjoint (a b : FiniteBlock formationShape) : Prop:=∀i j,a.labels i≠b.labels j

theorem formation_blocks_pairwise : formationBlocks.Pairwise FormationDisjoint := by
  have h4 : [formationAddBlock].Pairwise FormationDisjoint:=by simp
  have h3 : [formationScaleBlock,formationAddBlock].Pairwise FormationDisjoint:=by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact labelOffset_ne 750 800 (by decide) (by decide) (by decide)
    · exact h4
  have h2 : [formationDivideBlock,formationScaleBlock,formationAddBlock].Pairwise FormationDisjoint:=by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact labelOffset_ne 700 750 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 700 800 (by decide) (by decide) (by decide)
    · exact h3
  have h1 : [formationSampleBlock,formationDivideBlock,formationScaleBlock,formationAddBlock].Pairwise FormationDisjoint:=by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact labelOffset_ne 200 700 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 200 750 (by decide) (by decide) (by decide)
      · exact labelOffset_ne 200 800 (by decide) (by decide) (by decide)
    · exact h2
  change [formationInputBlock,formationSampleBlock,formationDivideBlock,formationScaleBlock,formationAddBlock].Pairwise FormationDisjoint
  apply List.pairwise_cons.mpr
  constructor
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact labelOffset_ne 100 200 (by decide) (by decide) (by decide)
    · exact labelOffset_ne 100 700 (by decide) (by decide) (by decide)
    · exact labelOffset_ne 100 750 (by decide) (by decide) (by decide)
    · exact labelOffset_ne 100 800 (by decide) (by decide) (by decide)
  · exact h1

theorem formation_prefix_disjoint (before after : List (FiniteBlock formationShape))
    (block : FiniteBlock formationShape) (h : formationBlocks=before++block::after) :
    ∀a∈before,∀i j,a.labels i≠block.labels j := by
  have hp:=formation_blocks_pairwise
  rw [h] at hp
  have cross:=(List.pairwise_append.mp hp).2.2
  intro a ha i j
  exact cross a ha block (by simp) i j

@[expose] def formationInputEmbedding : SubroutineEmbedding InputMatrixVM.inputProgram formationProgram:=by
  exact @finiteBlockEmbedding formationShape formationConstants formationFallback []
    [formationSampleBlock,formationDivideBlock,formationScaleBlock,formationAddBlock] formationInputBlock
    (by intro i;fin_cases i<;>rfl) (formation_prefix_disjoint _ _ _ rfl)
@[expose] def formationSampleEmbedding : SubroutineEmbedding SamplerMatrixVM.matrixProgram formationProgram:=by
  exact @finiteBlockEmbedding formationShape formationConstants formationFallback [formationInputBlock]
    [formationDivideBlock,formationScaleBlock,formationAddBlock] formationSampleBlock
    (by intro i;fin_cases i<;>rfl) (formation_prefix_disjoint _ _ _ rfl)
@[expose] def formationDivideEmbedding :
    SubroutineEmbedding (ComponentArithmeticVM.componentProgram .div false) formationProgram:=by
  exact @finiteBlockEmbedding formationShape formationConstants formationFallback [formationInputBlock,formationSampleBlock]
    [formationScaleBlock,formationAddBlock] formationDivideBlock
    (by intro i;fin_cases i<;>rfl) (formation_prefix_disjoint _ _ _ rfl)
@[expose] def formationScaleEmbedding :
    SubroutineEmbedding (ComponentArithmeticVM.componentProgram .mul false) formationProgram:=by
  exact @finiteBlockEmbedding formationShape formationConstants formationFallback [formationInputBlock,formationSampleBlock,formationDivideBlock]
    [formationAddBlock] formationScaleBlock
    (by intro i;fin_cases i<;>rfl) (formation_prefix_disjoint _ _ _ rfl)
@[expose] def formationAddEmbedding :
    SubroutineEmbedding (ComponentArithmeticVM.componentProgram .add true) formationProgram:=by
  exact @finiteBlockEmbedding formationShape formationConstants formationFallback [formationInputBlock,formationSampleBlock,formationDivideBlock,formationScaleBlock]
    [] formationAddBlock
    (by intro i;fin_cases i<;>rfl) (formation_prefix_disjoint _ _ _ rfl)

end SchurFormal.InitialFormationVM
