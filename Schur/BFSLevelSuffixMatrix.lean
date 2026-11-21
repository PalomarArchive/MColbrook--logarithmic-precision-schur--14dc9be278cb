module
public import Schur.BFSLevelSuffixFrame
public import Schur.MatrixMultiplyMetadata
public import Schur.AdjointRefinement
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem suffix_multiply_call {inputOrder cap n : ℕ}
    (k : LocalSplitKernel) (site : MultiplySite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (b a c out : ℕ)
    (hpc : s.pc=(multiplyEmbedding k site).labels 0)
    (h : MultiplyVM.KernelReady (projectState (multiplyEmbedding k site).toRegisterEmbedding 0 s) b n a c out)
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a+2*n*n≤out ∨ out+2*n*n≤a) (hc : c+2*n*n≤out ∨ out+2*n*n≤c)
    (hleft : MultiplyVM.memoryMatrix n a s.memory=X) (hright : MultiplyVM.memoryMatrix n c s.memory=Y) :
    let result:=runFrom (levelProgram k) A tape s (24*n^3+13*n^2+4*n+5)
    SuffixCallFrame k s result ∧ result.pc=(multiplyEmbedding k site).labels 80 ∧
      MultiplyVM.memoryMatrix n out result.memory=roundedMatrixMul b X Y ∧
      ∀addr,addr<out ∨ out+2*n*n≤addr → result.memory addr=s.memory addr := by
  let e:=multiplyEmbedding k site
  let src:=projectState e.toRegisterEmbedding 0 s
  let T:=24*n^3+13*n^2+4*n+5
  have execution:=MultiplyVM.matrix_return_steps A tape b n a c out src h.pc h.status h.precision h.order h.leftBase h.rightBase h.outputBase
  have status : (runFrom MultiplyVM.multiplyProgram A tape src T).status=.running:=by
    rw [execution]
    exact MultiplyVM.matrixReturn_running b n a c out src h.status h.precision h.order h.leftBase h.rightBase h.outputBase
  have metadata:=MultiplyVM.matrix_entry_return_metadata A tape src b n a c out h.pc h.status h.precision h.order h.leftBase h.rightBase h.outputBase
  have frame:=suffix_call_frame k e
    (by intro i;cases site <;>change 16+i.val≥16 ∧ 16+i.val<28 <;> have hi:=i.isLt <;>change i.val<12 at hi <;>omega)
    (by intro i;rw [multiplyEmbedding_naturals];have hi:=i.isLt;change i.val<16 at hi;omega)
    80 5 rfl (by intro pc hp;cases site <;>exact hp) A tape s T hpc
    ⟨by rw [execution];rfl,status,metadata.1,metadata.2⟩
  have value:=level_matrix_call k site A tape s b a c out hpc h X Y ha hc hleft hright
  exact ⟨frame.1,frame.2.1,value.2.1,value.2.2.2.2⟩

theorem suffix_adjoint_call {inputOrder cap m : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (b source target : ℕ)
    (hpc : s.pc=(adjointEmbedding k).labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 35=m) (hsrc : s.naturals 36=source) (hout : s.naturals 37=target)
    (hb : 2≤b) (hsep : source+2*(m*m)≤target) (hStore : StorageInvariant s)
    (C : Matrix (Fin m) (Fin m) ℂ) (hmem : MultiplyVM.memoryMatrix m source s.memory=C) :
    let result:=runFrom (levelProgram k) A tape s (17*(m*m)+6)
    SuffixCallFrame k s result ∧ result.pc=(adjointEmbedding k).labels 40 ∧
      MultiplyVM.memoryMatrix m target result.memory=star C ∧
      ∀addr,addr<target ∨ target+2*m*m≤addr → result.memory addr=s.memory addr := by
  let e:=adjointEmbedding k
  let src:=projectState e.toRegisterEmbedding 0 s
  have hFits : ∀addr,fitsPrecision b (s.memory addr):=by
    have stored:=hStore
    simp only [StorageInvariant,hp] at stored
    exact stored.2.2
  have actual:=AdjointVM.adjoint_entry_matrix A tape src b source target rfl hs hp hm hsrc hout hb hsep
    (fun _ _=>hFits _)
  have frame:=suffix_call_frame k e
    (by intro i;change 16≤16+i.val ∧ 16+i.val<28;have hi:=i.isLt;change i.val<3 at hi;omega)
    (by intro i;change 32≤32+i.val ∧ 32+i.val<52;have hi:=i.isLt;change i.val<14 at hi;omega)
    40 5 rfl (fun _ h=>h) A tape s (17*(m*m)+6) hpc
    ⟨actual.1,actual.2.1,actual.2.2.1.trans hp.symm,actual.2.2.2.1⟩
  refine ⟨frame.1,frame.2.1,?_,?_⟩
  · funext i j
    rw [frame.2.2.1]
    exact (actual.2.2.2.2.2.1 i j).trans (congrArg star (congrFun (congrFun hmem j) i))
  · intro a ha
    rw [frame.2.2.1]
    exact actual.2.2.2.2.2.2 a (by simpa only [Nat.mul_assoc] using ha)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
