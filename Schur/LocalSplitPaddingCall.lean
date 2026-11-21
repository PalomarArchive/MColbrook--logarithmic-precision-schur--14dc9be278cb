module
public import Schur.LocalSplitContext
public import Schur.CopyOutside
public import Schur.QRRectangular
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

@[expose] def paddingConfig (m r source target : ℕ) : CopyVM.Config :=
  ⟨m,r,source,target,r,m,0,0,0,0⟩

theorem padding_separated (m r source target : ℕ) (hr : r≤m)
    (hsep : target+2*m*m≤source) : CopyVM.Separated (paddingConfig m r source target) := by
  intro i hi j hj u hu v hv e f
  change i<m at hi
  change j<r at hj
  have hsrc : source≤address source r u v+e.val := by
    dsimp [address]
    omega
  have dst := address_bounds (base:=target) (n:=m) hi (show j<m by omega)
  have hf := f.isLt
  have hne : address source r u v+e.val≠address target m i j+f.val := by omega
  simpa only [CopyVM.sourceAddress,CopyVM.targetAddress,paddingConfig,Nat.zero_add] using hne

theorem padding_component_outside (m r source target i j c : ℕ) (hj : j<m)
    (hrj : r≤j) (hc : c<2) :
    ∀u,u<m→∀v,v<r→∀f:Fin 2,
      address target m i j+c≠CopyVM.targetAddress (paddingConfig m r source target) u v+f.val := by
  intro u hu v hv f heq
  have hm : v<m := by omega
  simp only [CopyVM.targetAddress,paddingConfig,Nat.zero_add] at heq
  have inject := address_component_injective hj hm hc f.isLt heq
  omega

theorem split_padding_copy_call {n cap m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (source target : ℕ) (hr : r≤m)
    (O : Matrix (Fin m) (Fin r) ℂ)
    (hpc : s.pc=3720) (hs : s.status=.running)
    (inputs : CopyVM.Inputs (projectState copyOEmbedding.toRegisterEmbedding 0 s)
      (paddingConfig m r source target))
    (hsep : target+2*m*m≤source)
    (hO : ∀i j,memoryComplex s.memory source r i.val j.val=O i j)
    (hzero : ∀i j:Fin m,r≤j.val→memoryComplex s.memory target m i.val j.val=0) :
    let t := runFrom splitProgram A tape s ((20*r+4)*m+5)
    SplitCallFrame s t ∧ t.pc=3760 ∧
      factorMemoryMatrix m t.memory target=qrPadToSquare hr O ∧
      (∀a,a<target ∨ target+2*m*m≤a→t.memory a=s.memory a) := by
  let e := copyOEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  let cfg := paddingConfig m r source target
  have hrun : runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)=CopyVM.copyAfter src cfg := by
    simpa only [cfg,paddingConfig] using CopyVM.copy_steps A tape src cfg inputs rfl
  have metadata := CopyVM.copyAfter_frame src cfg
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [copyO_embedding_reals];have h:i.val<2:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [copyO_embedding_naturals];have h:i.val<20:=i.isLt;omega
  have sourceFinish :
      (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).pc=40 ∧
      (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).status=.running ∧
      (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).precision=src.precision ∧
      (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).usedBits=src.usedBits := by
    rw [hrun]
    exact ⟨metadata.1,metadata.2.2.2.trans hs,metadata.2.1,metadata.2.2.1⟩
  have f := split_call_frame e lowR lowN 40 6 rfl (fun _ h=>h) A tape s ((20*r+4)*m+5) hpc sourceFinish
  have sep := padding_separated m r source target hr hsep
  have values := CopyVM.copy_program_matrix A tape src cfg inputs rfl sep (by change 0+r≤m;omega)
  refine ⟨f.1,f.2.1,?_,?_⟩
  · rw [f.2.2.1]
    funext i j
    by_cases hj : j.val<r
    · let jj : Fin r := ⟨j.val,hj⟩
      have hv : memoryComplex (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).memory
          target m i.val j.val=memoryComplex s.memory source r i.val jj.val := by
        simpa only [cfg,paddingConfig,Nat.zero_add,jj,src,projectState] using values i jj
      simpa only [factorMemoryMatrix,qrPadToSquare,dite_eq_left hj,jj,src,projectState] using hv.trans (hO i jj)
    · have hout (c:Fin 2) : ∀u,u<cfg.rows→∀v,v<cfg.cols→∀f:Fin 2,
          address target m i.val j.val+c.val≠CopyVM.targetAddress cfg u v+f.val := by
        intro u hu v hv f
        exact padding_component_outside m r source target i.val j.val c.val j.isLt
          (by omega) c.isLt u hu v hv f
      have hre : (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).memory
          (address target m i.val j.val)=src.memory (address target m i.val j.val) := by
        simpa only [cfg,paddingConfig,Fin.val_zero,Nat.add_zero] using
          CopyVM.copy_program_memory_outside_all A tape src cfg inputs rfl
            (address target m i.val j.val) (by simpa only [Fin.val_zero,Nat.add_zero] using hout 0)
      have him : (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).memory
          (address target m i.val j.val+1)=src.memory (address target m i.val j.val+1) := by
        simpa only [cfg,paddingConfig] using CopyVM.copy_program_memory_outside_all A tape src cfg inputs rfl
          (address target m i.val j.val+1) (by simpa only [Fin.val_one] using hout 1)
      have eq : memoryComplex (runFrom CopyVM.copyProgram A tape src ((20*r+4)*m+5)).memory
          target m i.val j.val=memoryComplex s.memory target m i.val j.val := by
        simp only [memoryComplex,hre,him]
        rfl
      change memoryComplex _ target m i.val j.val=_
      rw [eq,hzero i j (by omega)]
      simp [qrPadToSquare,hj]
  · intro a ha
    rw [f.2.2.1]
    apply CopyVM.copy_program_memory_outside_all A tape src cfg inputs rfl a
    intro u hu v hv c heq
    change u<m at hu
    change v<r at hv
    have bounds := address_bounds (base:=target) (n:=m) hu (show v<m by omega)
    have hc := c.isLt
    simp only [cfg,paddingConfig,CopyVM.targetAddress,Nat.zero_add] at heq
    omega

#print axioms padding_separated
#print axioms padding_component_outside
#print axioms split_padding_copy_call
end SchurFormal.LocalSplitVM
