module
public import Schur.CheckedNewtonProgram
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem initialScan_return : newtonProgram.code 112=.jump 13 :=
  linkedCode_return (s:=newtonShape) newtonFallback [] [scanU,scanR,scanX,scanY,inverseBlock,addBlock,halfBlock] initialScan (by
    intro c hc;simp at hc)

theorem scanU_return : newtonProgram.code 132=.jump 28 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan] [scanR,scanX,scanY,inverseBlock,addBlock,halfBlock] scanU (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=120+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega)

theorem scanR_return : newtonProgram.code 152=.jump 34 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan,scanU] [scanX,scanY,inverseBlock,addBlock,halfBlock] scanR (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=140+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 120+i.val=140+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega)

theorem scanX_return : newtonProgram.code 172=.jump 40 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan,scanU,scanR] [scanY,inverseBlock,addBlock,halfBlock] scanX (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=160+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 120+i.val=160+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 140+i.val=160+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega)

theorem scanY_return : newtonProgram.code 192=.jump 57 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan,scanU,scanR,scanX] [inverseBlock,addBlock,halfBlock] scanY (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=180+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 120+i.val=180+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 140+i.val=180+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 160+i.val=180+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega)

theorem inverseBlock_return : newtonProgram.code 2300=.jump 22 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan,scanU,scanR,scanX,scanY] [addBlock,halfBlock] inverseBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=200+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 120+i.val=200+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 140+i.val=200+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 160+i.val=200+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 180+i.val=200+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega)

theorem addBlock_return : newtonProgram.code 2418=.jump 46 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan,scanU,scanR,scanX,scanY,inverseBlock] [halfBlock] addBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=2400+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 120+i.val=2400+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 140+i.val=2400+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 160+i.val=2400+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 180+i.val=2400+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 200+i.val=2400+j.val at hv
      have hi : i.val < 2101 := i.isLt
      omega)

theorem halfBlock_return : newtonProgram.code 2448=.jump 52 :=
  linkedCode_return (s:=newtonShape) newtonFallback [initialScan,scanU,scanR,scanX,scanY,inverseBlock,addBlock] [] halfBlock (by
    intro c hc i j heq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv := congrArg Fin.val heq
      change 100+i.val=2430+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 120+i.val=2430+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 140+i.val=2430+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 160+i.val=2430+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 180+i.val=2430+j.val at hv
      have hi : i.val < 13 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 200+i.val=2430+j.val at hv
      have hi : i.val < 2101 := i.isLt
      omega
    · have hv := congrArg Fin.val heq
      change 2400+i.val=2430+j.val at hv
      have hi : i.val < 19 := i.isLt
      omega)

#print axioms initialScan_return
#print axioms scanU_return
#print axioms scanR_return
#print axioms scanX_return
#print axioms scanY_return
#print axioms inverseBlock_return
#print axioms addBlock_return
#print axioms halfBlock_return
end SchurFormal.CheckedNewtonVM
