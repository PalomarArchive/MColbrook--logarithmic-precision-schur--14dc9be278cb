module
public import Schur.BFSLevelSuffixFrame
public import Schur.MaskMemory
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_mask_call {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (b n base marker : ℕ)
    (hpc : s.pc=(maskEmbedding k).labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 32=n) (hbase : s.naturals 35=base) (hm : s.naturals 36=marker) :
    let result:=runFrom (levelProgram k) A tape s ((10*n+8)*n+7)
    SuffixCallFrame k s result ∧ result.pc=(maskEmbedding k).labels 50 ∧
      ∀a,a<base ∨ base+2*n*n≤a → result.memory a=s.memory a := by
  let e:=maskEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 s
  have execution:=MaskVM.mask_steps A tape src b n base marker rfl hs hp hn hbase hm
  have metadata:=MaskVM.maskAfter_frame src n base marker
  have frame:=suffix_call_frame k e
    (by intro i;change 16≤16+i.val ∧ 16+i.val<28;have hi:=i.isLt;change i.val<2 at hi;omega)
    (by intro i;change 32≤32+i.val ∧ 32+i.val<52;have hi:=i.isLt;change i.val<12 at hi;omega)
    50 3 rfl (fun _ h=>h) A tape s ((10*n+8)*n+7) hpc
    (by dsimp only;rw [execution];exact ⟨metadata.1,metadata.2.2.2.trans hs,metadata.2.1,metadata.2.2.1⟩)
  refine ⟨frame.1,frame.2.1,?_⟩
  intro a ha
  rw [frame.2.2.1,execution]
  exact MaskVM.rowsAfter_memory_outside (MaskVM.setupAfter src) n base marker 0 0 n a (by omega) ha

theorem suffix_mask_value {inputOrder cap n : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (b base marker : ℕ)
    (hpc : s.pc=(maskEmbedding k).labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 32=n) (hbase : s.naturals 35=base) (hm : s.naturals 36=marker)
    (nodes : List BlockNode) (hsum : (nodes.map BlockNode.order).sum=n)
    (hsep : marker+n≤base ∨ base+2*n*n≤marker)
    (hmarkers : ∀j,j<n→(realValue (s.memory (marker+j))=0 ↔ boundaryMarker nodes j=false))
    (C : Matrix (Fin n) (Fin n) ℂ) (hmem : MultiplyVM.memoryMatrix n base s.memory=C) :
    MultiplyVM.memoryMatrix n base (runFrom (levelProgram k) A tape s ((10*n+8)*n+7)).memory=maskedValue nodes C := by
  let e:=maskEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 s
  have execution:=MaskVM.mask_steps A tape src b n base marker rfl hs hp hn hbase hm
  have metadata:=MaskVM.maskAfter_frame src n base marker
  have frame:=kernel_subroutine_call e 50 3 rfl (fun _ h=>h) A tape s ((10*n+8)*n+7) hpc
    (by dsimp only;rw [execution];exact ⟨metadata.1,metadata.2.2.2.trans hs⟩)
  funext i j
  rw [frame.2.2.1]
  have value:=MaskVM.mask_program_value A tape src b n base marker rfl hs hp hn hbase hm nodes hsum hsep hmarkers i j
  exact value.trans (congrFun (congrFun (congrArg (maskedValue nodes) hmem) i) j)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
