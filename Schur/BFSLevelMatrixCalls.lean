module
public import Schur.BFSLevelCounterFrame
public import Schur.MatrixMultiplyDisjointMemory
public import Schur.MatrixMultiplyOutside
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

inductive MultiplySite where
  | basis | left | raw

@[expose] def multiplyEmbedding (k : LocalSplitKernel) : MultiplySite→
    SubroutineEmbedding MultiplyVM.multiplyProgram (levelProgram k)
  | .basis => multiplyQEmbedding k
  | .left => multiplyLeftEmbedding k
  | .raw => multiplyRawEmbedding k

theorem multiplyEmbedding_active (k : LocalSplitKernel) (site : MultiplySite)
    (pc : Fin (MultiplyVM.multiplyProgram.extraLabels+1)) (hpc : pc≠80) :
    (multiplyEmbedding k site).active pc := by
  cases site <;> exact hpc

theorem multiplyEmbedding_naturals (k : LocalSplitKernel) (site : MultiplySite)
    (i : Fin (MultiplyVM.multiplyProgram.extraNaturals+3)) :
    ((multiplyEmbedding k site).naturals i).val=32+i.val := by
  cases site <;> rfl

/-- Every one of the three actual whole-matrix products has the source rounded-dot order. -/
theorem level_matrix_call {inputOrder cap n : ℕ}
    (k : LocalSplitKernel) (site : MultiplySite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (b a c out : ℕ)
    (hpc : s.pc=(multiplyEmbedding k site).labels 0)
    (h : MultiplyVM.KernelReady
      (projectState (multiplyEmbedding k site).toRegisterEmbedding 0 s) b n a c out)
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ha : a+2*n*n≤out ∨ out+2*n*n≤a)
    (hc : c+2*n*n≤out ∨ out+2*n*n≤c)
    (hleft : MultiplyVM.memoryMatrix n a s.memory=X)
    (hright : MultiplyVM.memoryMatrix n c s.memory=Y) :
    let e := multiplyEmbedding k site
    let u := projectState e.toRegisterEmbedding 0 s
    let T := 24*n^3+13*n^2+4*n+5
    let f := runFrom (levelProgram k) A tape s T
    StateRelation e.toRegisterEmbedding (MultiplyVM.matrixReturnAfter b n a c out u) f ∧
      MultiplyVM.memoryMatrix n out f.memory=roundedMatrixMul b X Y ∧
      (∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 52≤r.val →
        f.naturals r=s.naturals r) ∧
      CounterFrame k s f ∧
      ∀addr,addr<out ∨ out+2*n*n≤addr → f.memory addr=s.memory addr := by
  dsimp only
  let e := multiplyEmbedding k site
  let u := projectState e.toRegisterEmbedding 0 s
  let T := 24*n^3+13*n^2+4*n+5
  let f := runFrom (levelProgram k) A tape s T
  have hsource := MultiplyVM.matrix_return_steps A tape b n a c out u
    h.pc h.status h.precision h.order h.leftBase h.rightBase h.outputBase
  have hpref := MultiplyVM.matrix_prefix_active A tape b n a c out u
    h.pc h.status h.precision h.order h.leftBase h.rightBase h.outputBase
  have hrel : StateRelation e.toRegisterEmbedding u s := projectState_relation _ 0 s hpc
  have hactive : ∀j,j<T→e.active (runFrom MultiplyVM.multiplyProgram A tape u j).pc :=
    fun j hj=>multiplyEmbedding_active k site _ (hpref j hj)
  have href := runFrom_subroutine e A tape u s hrel T (fun j hj _=>hactive j hj)
  rw [hsource] at href
  have hmemory : f.memory=(runFrom MultiplyVM.multiplyProgram A tape u T).memory := by
    rw [hsource]
    exact href.2.2.2.1
  have hvalue := MultiplyVM.matrix_return_program_value_disjoint A tape b a c out u h
    X Y ha hc hleft hright
  have hnframe : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 52≤r.val →
      f.naturals r=s.naturals r := by
    intro r hr
    exact subroutine_natural_frame e A tape u s hrel T hactive r (by
      intro i heq
      have hv := congrArg Fin.val heq
      rw [multiplyEmbedding_naturals] at hv
      have hi : i.val<16 := i.isLt
      rcases hr with hr|hr <;> omega)
  refine ⟨href,by rw [hmemory]; exact hvalue,hnframe,?_,?_⟩
  · exact ⟨hnframe 58 (Or.inr (by change (52:ℕ)≤58; decide)),
      hnframe 59 (Or.inr (by change (52:ℕ)≤59; decide))⟩
  · intro addr haddr
    rw [hmemory]
    exact MultiplyVM.matrix_return_memory_outside_interval A tape b n a c out addr u h haddr

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
