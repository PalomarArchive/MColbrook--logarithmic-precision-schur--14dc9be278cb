module
public import Schur.LocalSplitConstants
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

@[expose] def shiftEmbedding : SubroutineEmbedding (InitialShiftVM.shiftProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [] [newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] shiftBlock shift_constants (by
    intro c hc;simp at hc)

theorem shift_return : splitProgram.code 334=.jump 50 :=
  linkedCode_return (s:=splitShape) splitFallback
    [] [newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] shiftBlock (by
    intro c hc;simp at hc)

theorem shift_embedding_reals (i : Fin (InitialShiftVM.shiftProgram).realRegisters) :
    (shiftEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem shift_embedding_naturals (i : Fin ((InitialShiftVM.shiftProgram).extraNaturals+3)) :
    (shiftEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem shift_embedding_labels (i : Fin ((InitialShiftVM.shiftProgram).extraLabels+1)) :
    (shiftEmbedding.labels i).val=300+i.val := rfl

@[expose] def newtonEmbedding : SubroutineEmbedding (CheckedNewtonVM.newtonProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock] [fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] newtonBlock newton_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=400+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
)

theorem newton_return : splitProgram.code 2899=.jump 65 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock] [fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] newtonBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=400+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
)

theorem newton_embedding_reals (i : Fin (CheckedNewtonVM.newtonProgram).realRegisters) :
    (newtonEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem newton_embedding_naturals (i : Fin ((CheckedNewtonVM.newtonProgram).extraNaturals+3)) :
    (newtonEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem newton_embedding_labels (i : Fin ((CheckedNewtonVM.newtonProgram).extraLabels+1)) :
    (newtonEmbedding.labels i).val=400+i.val := rfl

@[expose] def fillIEmbedding : SubroutineEmbedding (FillVM.fillProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock] [diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] fillIBlock fillI_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3000+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3000+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
)

theorem fillI_return : splitProgram.code 3010=.jump 70 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock] [diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] fillIBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3000+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3000+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
)

theorem fillI_embedding_reals (i : Fin (FillVM.fillProgram).realRegisters) :
    (fillIEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem fillI_embedding_naturals (i : Fin ((FillVM.fillProgram).extraNaturals+3)) :
    (fillIEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem fillI_embedding_labels (i : Fin ((FillVM.fillProgram).extraLabels+1)) :
    (fillIEmbedding.labels i).val=3000+i.val := rfl

@[expose] def diagonalIEmbedding : SubroutineEmbedding (StridedFillVM.stridedFillProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock] [subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] diagonalIBlock diagonalI_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3020+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3020+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3020+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
)

theorem diagonalI_return : splitProgram.code 3030=.jump 80 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock] [subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] diagonalIBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3020+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3020+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3020+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
)

theorem diagonalI_embedding_reals (i : Fin (StridedFillVM.stridedFillProgram).realRegisters) :
    (diagonalIEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem diagonalI_embedding_naturals (i : Fin ((StridedFillVM.stridedFillProgram).extraNaturals+3)) :
    (diagonalIEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem diagonalI_embedding_labels (i : Fin ((StridedFillVM.stridedFillProgram).extraLabels+1)) :
    (diagonalIEmbedding.labels i).val=3020+i.val := rfl

@[expose] def subtractEmbedding : SubroutineEmbedding (ComponentArithmeticVM.componentProgram .sub true) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock] [halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] subtractBlock subtract_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3040+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3040+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3040+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3040+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
)

theorem subtract_return : splitProgram.code 3058=.jump 90 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock] [halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] subtractBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3040+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3040+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3040+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3040+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
)

theorem subtract_embedding_reals (i : Fin (ComponentArithmeticVM.componentProgram .sub true).realRegisters) :
    (subtractEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem subtract_embedding_naturals (i : Fin ((ComponentArithmeticVM.componentProgram .sub true).extraNaturals+3)) :
    (subtractEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem subtract_embedding_labels (i : Fin ((ComponentArithmeticVM.componentProgram .sub true).extraLabels+1)) :
    (subtractEmbedding.labels i).val=3040+i.val := rfl

@[expose] def halfEmbedding : SubroutineEmbedding (ComponentArithmeticVM.componentProgram .mul false) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock] [scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] halfBlock half_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3060+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3060+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3060+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3060+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3060+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
)

theorem half_return : splitProgram.code 3078=.jump 100 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock] [scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] halfBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3060+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3060+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3060+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3060+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3060+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
)

theorem half_embedding_reals (i : Fin (ComponentArithmeticVM.componentProgram .mul false).realRegisters) :
    (halfEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem half_embedding_naturals (i : Fin ((ComponentArithmeticVM.componentProgram .mul false).extraNaturals+3)) :
    (halfEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem half_embedding_labels (i : Fin ((ComponentArithmeticVM.componentProgram .mul false).extraLabels+1)) :
    (halfEmbedding.labels i).val=3060+i.val := rfl

@[expose] def scanPEmbedding : SubroutineEmbedding (MagnitudeScanVM.scanProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock] [rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] scanPBlock scanP_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3080+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3080+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3080+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3080+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3080+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3080+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
)

theorem scanP_return : splitProgram.code 3092=.jump 110 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock] [rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] scanPBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3080+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3080+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3080+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3080+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3080+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3080+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
)

theorem scanP_embedding_reals (i : Fin (MagnitudeScanVM.scanProgram).realRegisters) :
    (scanPEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanP_embedding_naturals (i : Fin ((MagnitudeScanVM.scanProgram).extraNaturals+3)) :
    (scanPEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanP_embedding_labels (i : Fin ((MagnitudeScanVM.scanProgram).extraLabels+1)) :
    (scanPEmbedding.labels i).val=3080+i.val := rfl

@[expose] def rankEmbedding : SubroutineEmbedding (TraceRankControllerVM.rankProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock] [samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] rankBlock rank_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3100+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3100+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3100+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3100+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3100+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3100+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3100+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem rank_return : splitProgram.code 3174=.jump 120 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock] [samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] rankBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3100+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3100+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3100+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3100+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3100+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3100+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3100+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem rank_embedding_reals (i : Fin (TraceRankControllerVM.rankProgram).realRegisters) :
    (rankEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem rank_embedding_naturals (i : Fin ((TraceRankControllerVM.rankProgram).extraNaturals+3)) :
    (rankEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem rank_embedding_labels (i : Fin ((TraceRankControllerVM.rankProgram).extraLabels+1)) :
    (rankEmbedding.labels i).val=3100+i.val := rfl

@[expose] def samplerEmbedding : SubroutineEmbedding (SamplerMatrixVM.matrixProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock] [fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] samplerBlock sampler_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3200+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3200+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3200+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3200+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3200+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3200+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3200+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3200+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
)

theorem sampler_return : splitProgram.code 3649=.jump 150 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock] [fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] samplerBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3200+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3200+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3200+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3200+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3200+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3200+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3200+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3200+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
)

theorem sampler_embedding_reals (i : Fin (SamplerMatrixVM.matrixProgram).realRegisters) :
    (samplerEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem sampler_embedding_naturals (i : Fin ((SamplerMatrixVM.matrixProgram).extraNaturals+3)) :
    (samplerEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem sampler_embedding_labels (i : Fin ((SamplerMatrixVM.matrixProgram).extraLabels+1)) :
    (samplerEmbedding.labels i).val=3200+i.val := rfl

@[expose] def fillOEmbedding : SubroutineEmbedding (FillVM.fillProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock] [copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] fillOBlock fillO_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3700+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3700+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3700+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3700+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3700+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3700+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3700+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3700+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3700+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
)

theorem fillO_return : splitProgram.code 3710=.jump 160 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock] [copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] fillOBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3700+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3700+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3700+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3700+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3700+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3700+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3700+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3700+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3700+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
)

theorem fillO_embedding_reals (i : Fin (FillVM.fillProgram).realRegisters) :
    (fillOEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem fillO_embedding_naturals (i : Fin ((FillVM.fillProgram).extraNaturals+3)) :
    (fillOEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem fillO_embedding_labels (i : Fin ((FillVM.fillProgram).extraLabels+1)) :
    (fillOEmbedding.labels i).val=3700+i.val := rfl

@[expose] def copyOEmbedding : SubroutineEmbedding (CopyVM.copyProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock] [scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] copyOBlock copyO_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3720+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3720+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3720+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3720+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3720+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3720+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3720+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3720+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3720+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3720+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
)

theorem copyO_return : splitProgram.code 3760=.jump 180 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock] [scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] copyOBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3720+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3720+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3720+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3720+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3720+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3720+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3720+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3720+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3720+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3720+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
)

theorem copyO_embedding_reals (i : Fin (CopyVM.copyProgram).realRegisters) :
    (copyOEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem copyO_embedding_naturals (i : Fin ((CopyVM.copyProgram).extraNaturals+3)) :
    (copyOEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem copyO_embedding_labels (i : Fin ((CopyVM.copyProgram).extraLabels+1)) :
    (copyOEmbedding.labels i).val=3720+i.val := rfl

@[expose] def scanOEmbedding : SubroutineEmbedding (MagnitudeScanVM.scanProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock] [multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] scanOBlock scanO_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3770+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3770+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3770+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3770+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3770+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3770+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3770+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3770+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3770+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3770+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=3770+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
)

theorem scanO_return : splitProgram.code 3782=.jump 190 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock] [multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] scanOBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3770+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3770+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3770+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3770+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3770+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3770+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3770+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3770+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3770+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3770+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=3770+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
)

theorem scanO_embedding_reals (i : Fin (MagnitudeScanVM.scanProgram).realRegisters) :
    (scanOEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanO_embedding_naturals (i : Fin ((MagnitudeScanVM.scanProgram).extraNaturals+3)) :
    (scanOEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanO_embedding_labels (i : Fin ((MagnitudeScanVM.scanProgram).extraLabels+1)) :
    (scanOEmbedding.labels i).val=3770+i.val := rfl

@[expose] def multiplyEmbedding : SubroutineEmbedding (MultiplyVM.multiplyProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock] [scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] multiplyBlock multiply_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3800+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3800+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3800+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3800+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3800+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3800+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3800+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3800+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3800+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3800+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=3800+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=3800+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem multiply_return : splitProgram.code 3880=.jump 200 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock] [scanABlock,factorBlock,scanUBlock,scanRBlock,adjointBlock] multiplyBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3800+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3800+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3800+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3800+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3800+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3800+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3800+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3800+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3800+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3800+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=3800+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=3800+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem multiply_embedding_reals (i : Fin (MultiplyVM.multiplyProgram).realRegisters) :
    (multiplyEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem multiply_embedding_naturals (i : Fin ((MultiplyVM.multiplyProgram).extraNaturals+3)) :
    (multiplyEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem multiply_embedding_labels (i : Fin ((MultiplyVM.multiplyProgram).extraLabels+1)) :
    (multiplyEmbedding.labels i).val=3800+i.val := rfl

@[expose] def scanAEmbedding : SubroutineEmbedding (MagnitudeScanVM.scanProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock] [factorBlock,scanUBlock,scanRBlock,adjointBlock] scanABlock scanA_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3900+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3900+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3900+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3900+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3900+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3900+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3900+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3900+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3900+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3900+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=3900+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=3900+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=3900+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
)

theorem scanA_return : splitProgram.code 3912=.jump 210 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock] [factorBlock,scanUBlock,scanRBlock,adjointBlock] scanABlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=3900+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=3900+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=3900+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=3900+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=3900+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=3900+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=3900+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=3900+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=3900+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=3900+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=3900+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=3900+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=3900+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
)

theorem scanA_embedding_reals (i : Fin (MagnitudeScanVM.scanProgram).realRegisters) :
    (scanAEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanA_embedding_naturals (i : Fin ((MagnitudeScanVM.scanProgram).extraNaturals+3)) :
    (scanAEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanA_embedding_labels (i : Fin ((MagnitudeScanVM.scanProgram).extraLabels+1)) :
    (scanAEmbedding.labels i).val=3900+i.val := rfl

@[expose] def factorEmbedding : SubroutineEmbedding (QRFactorVM.factorProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock] [scanUBlock,scanRBlock,adjointBlock] factorBlock factor_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=4000+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=4000+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=4000+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=4000+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=4000+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=4000+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=4000+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=4000+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=4000+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=4000+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=4000+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=4000+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=4000+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=4000+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem factor_return : splitProgram.code 5500=.jump 220 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock] [scanUBlock,scanRBlock,adjointBlock] factorBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=4000+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=4000+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=4000+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=4000+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=4000+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=4000+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=4000+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=4000+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=4000+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=4000+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=4000+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=4000+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=4000+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=4000+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem factor_embedding_reals (i : Fin (QRFactorVM.factorProgram).realRegisters) :
    (factorEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem factor_embedding_naturals (i : Fin ((QRFactorVM.factorProgram).extraNaturals+3)) :
    (factorEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem factor_embedding_labels (i : Fin ((QRFactorVM.factorProgram).extraLabels+1)) :
    (factorEmbedding.labels i).val=4000+i.val := rfl

@[expose] def scanUEmbedding : SubroutineEmbedding (MagnitudeScanVM.scanProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock] [scanRBlock,adjointBlock] scanUBlock scanU_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=5510+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=5510+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=5510+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=5510+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=5510+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=5510+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=5510+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=5510+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=5510+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=5510+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=5510+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=5510+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=5510+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=5510+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 4000+i.val=5510+j.val at hv
      have hi : i.val<1501 := i.isLt
      omega
)

theorem scanU_return : splitProgram.code 5522=.jump 230 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock] [scanRBlock,adjointBlock] scanUBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=5510+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=5510+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=5510+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=5510+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=5510+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=5510+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=5510+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=5510+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=5510+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=5510+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=5510+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=5510+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=5510+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=5510+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 4000+i.val=5510+j.val at hv
      have hi : i.val<1501 := i.isLt
      omega
)

theorem scanU_embedding_reals (i : Fin (MagnitudeScanVM.scanProgram).realRegisters) :
    (scanUEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanU_embedding_naturals (i : Fin ((MagnitudeScanVM.scanProgram).extraNaturals+3)) :
    (scanUEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanU_embedding_labels (i : Fin ((MagnitudeScanVM.scanProgram).extraLabels+1)) :
    (scanUEmbedding.labels i).val=5510+i.val := rfl

@[expose] def scanREmbedding : SubroutineEmbedding (MagnitudeScanVM.scanProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock] [adjointBlock] scanRBlock scanR_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=5530+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=5530+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=5530+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=5530+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=5530+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=5530+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=5530+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=5530+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=5530+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=5530+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=5530+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 4000+i.val=5530+j.val at hv
      have hi : i.val<1501 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 5510+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem scanR_return : splitProgram.code 5542=.jump 240 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock] [adjointBlock] scanRBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=5530+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=5530+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=5530+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=5530+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=5530+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=5530+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=5530+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=5530+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=5530+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=5530+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=5530+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 4000+i.val=5530+j.val at hv
      have hi : i.val<1501 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 5510+i.val=5530+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem scanR_embedding_reals (i : Fin (MagnitudeScanVM.scanProgram).realRegisters) :
    (scanREmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanR_embedding_naturals (i : Fin ((MagnitudeScanVM.scanProgram).extraNaturals+3)) :
    (scanREmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem scanR_embedding_labels (i : Fin ((MagnitudeScanVM.scanProgram).extraLabels+1)) :
    (scanREmbedding.labels i).val=5530+i.val := rfl

@[expose] def adjointEmbedding : SubroutineEmbedding (AdjointVM.adjointProgram) splitProgram :=
  finiteBlockEmbedding (s:=splitShape) splitConstants splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock] [] adjointBlock adjoint_constants (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=5600+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=5600+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=5600+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=5600+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=5600+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=5600+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=5600+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=5600+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=5600+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=5600+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=5600+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 4000+i.val=5600+j.val at hv
      have hi : i.val<1501 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 5510+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 5530+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem adjoint_return : splitProgram.code 5640=.jump 5999 :=
  linkedCode_return (s:=splitShape) splitFallback
    [shiftBlock,newtonBlock,fillIBlock,diagonalIBlock,subtractBlock,halfBlock,scanPBlock,rankBlock,samplerBlock,fillOBlock,copyOBlock,scanOBlock,multiplyBlock,scanABlock,factorBlock,scanUBlock,scanRBlock] [] adjointBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv:=congrArg Fin.val heq
      change 300+i.val=5600+j.val at hv
      have hi : i.val<35 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 400+i.val=5600+j.val at hv
      have hi : i.val<2500 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3000+i.val=5600+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3020+i.val=5600+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3040+i.val=5600+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3060+i.val=5600+j.val at hv
      have hi : i.val<19 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3080+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3100+i.val=5600+j.val at hv
      have hi : i.val<76 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3200+i.val=5600+j.val at hv
      have hi : i.val<450 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3700+i.val=5600+j.val at hv
      have hi : i.val<11 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3720+i.val=5600+j.val at hv
      have hi : i.val<41 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3770+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3800+i.val=5600+j.val at hv
      have hi : i.val<81 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 3900+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 4000+i.val=5600+j.val at hv
      have hi : i.val<1501 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 5510+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
    · have hv:=congrArg Fin.val heq
      change 5530+i.val=5600+j.val at hv
      have hi : i.val<13 := i.isLt
      omega
)

theorem adjoint_embedding_reals (i : Fin (AdjointVM.adjointProgram).realRegisters) :
    (adjointEmbedding.reals i).val=i.val := by change 0+i.val=i.val;omega

theorem adjoint_embedding_naturals (i : Fin ((AdjointVM.adjointProgram).extraNaturals+3)) :
    (adjointEmbedding.naturals i).val=i.val := by change 0+i.val=i.val;omega

theorem adjoint_embedding_labels (i : Fin ((AdjointVM.adjointProgram).extraLabels+1)) :
    (adjointEmbedding.labels i).val=5600+i.val := rfl

#print axioms shift_return
#print axioms shift_embedding_reals
#print axioms shift_embedding_naturals
#print axioms shift_embedding_labels
#print axioms newton_return
#print axioms newton_embedding_reals
#print axioms newton_embedding_naturals
#print axioms newton_embedding_labels
#print axioms fillI_return
#print axioms fillI_embedding_reals
#print axioms fillI_embedding_naturals
#print axioms fillI_embedding_labels
#print axioms diagonalI_return
#print axioms diagonalI_embedding_reals
#print axioms diagonalI_embedding_naturals
#print axioms diagonalI_embedding_labels
#print axioms subtract_return
#print axioms subtract_embedding_reals
#print axioms subtract_embedding_naturals
#print axioms subtract_embedding_labels
#print axioms half_return
#print axioms half_embedding_reals
#print axioms half_embedding_naturals
#print axioms half_embedding_labels
#print axioms scanP_return
#print axioms scanP_embedding_reals
#print axioms scanP_embedding_naturals
#print axioms scanP_embedding_labels
#print axioms rank_return
#print axioms rank_embedding_reals
#print axioms rank_embedding_naturals
#print axioms rank_embedding_labels
#print axioms sampler_return
#print axioms sampler_embedding_reals
#print axioms sampler_embedding_naturals
#print axioms sampler_embedding_labels
#print axioms fillO_return
#print axioms fillO_embedding_reals
#print axioms fillO_embedding_naturals
#print axioms fillO_embedding_labels
#print axioms copyO_return
#print axioms copyO_embedding_reals
#print axioms copyO_embedding_naturals
#print axioms copyO_embedding_labels
#print axioms scanO_return
#print axioms scanO_embedding_reals
#print axioms scanO_embedding_naturals
#print axioms scanO_embedding_labels
#print axioms multiply_return
#print axioms multiply_embedding_reals
#print axioms multiply_embedding_naturals
#print axioms multiply_embedding_labels
#print axioms scanA_return
#print axioms scanA_embedding_reals
#print axioms scanA_embedding_naturals
#print axioms scanA_embedding_labels
#print axioms factor_return
#print axioms factor_embedding_reals
#print axioms factor_embedding_naturals
#print axioms factor_embedding_labels
#print axioms scanU_return
#print axioms scanU_embedding_reals
#print axioms scanU_embedding_naturals
#print axioms scanU_embedding_labels
#print axioms scanR_return
#print axioms scanR_embedding_reals
#print axioms scanR_embedding_naturals
#print axioms scanR_embedding_labels
#print axioms adjoint_return
#print axioms adjoint_embedding_reals
#print axioms adjoint_embedding_naturals
#print axioms adjoint_embedding_labels
end SchurFormal.LocalSplitVM
