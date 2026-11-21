module
public import Schur.LocalSplitContext
public import Schur.MatrixMultiplyMetadata
public import Schur.MatrixMultiplyOutside
public import Schur.MatrixMultiplyDisjointMemory
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_multiply_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b left right output : ℕ)
    (X Y : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=3800) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 0=m) (hl : s.naturals 3=left) (hr : s.naturals 4=right)
    (ho : s.naturals 5=output) (hleft : left+2*m*m≤output) (hright : right+2*m*m≤output)
    (hX : factorMemoryMatrix m s.memory left=X) (hY : factorMemoryMatrix m s.memory right=Y) :
    let t := runFrom splitProgram A tape s (24*m^3+13*m^2+4*m+5)
    SplitCallFrame s t ∧ t.pc=3880 ∧ factorMemoryMatrix m t.memory output=roundedMatrixMul b X Y ∧
      (∀a,a<output ∨ output+2*m*m≤a→t.memory a=s.memory a) := by
  let e := multiplyEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have ready : KernelReady src b m left right output := ⟨rfl,hs,hp,hn,hl,hr,ho⟩
  have execution := matrix_return_steps A tape b m left right output src rfl hs hp hn hl hr ho
  have metadata := matrix_entry_return_metadata A tape src b m left right output rfl hs hp hn hl hr ho
  have status : (runFrom multiplyProgram A tape src (24*m^3+13*m^2+4*m+5)).status=.running := by
    rw [execution]
    exact matrixReturn_running b m left right output src hs hp hn hl hr ho
  have pc : (runFrom multiplyProgram A tape src (24*m^3+13*m^2+4*m+5)).pc=80 := by
    rw [execution];rfl
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [multiply_embedding_reals];have h:i.val<12:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [multiply_embedding_naturals];have h:i.val<16:=i.isLt;omega
  have f := split_call_frame e lowR lowN 80 5 rfl (fun _ h=>h) A tape s
    (24*m^3+13*m^2+4*m+5) hpc ⟨pc,status,metadata.1,metadata.2⟩
  have value := matrix_return_program_value_disjoint A tape b left right output src ready X Y
    (Or.inl hleft) (Or.inl hright) hX hY
  refine ⟨f.1,f.2.1,?_,?_⟩
  · rw [f.2.2.1]
    exact value
  · intro a ha
    rw [f.2.2.1]
    exact matrix_return_memory_outside_interval A tape b m left right output a src ready ha

#print axioms split_multiply_call
end SchurFormal.LocalSplitVM
