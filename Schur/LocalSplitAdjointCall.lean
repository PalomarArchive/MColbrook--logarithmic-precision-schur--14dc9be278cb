module
public import Schur.LocalSplitContext
public import Schur.LocalSplitControl
public import Schur.AdjointDisjointMemory
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_adjoint_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData)
    (U : Matrix (Fin p.m) (Fin p.m) ℂ) (hb : 2≤b)
    (hpc : s.pc=5600) (hs : s.status=.running) (hp : s.precision=some b)
    (hn3 : s.naturals 3=p.m) (hn4 : s.naturals 4=rangeU p.work p.m)
    (hn5 : s.naturals 5=p.basis) (hsep : p.basis+2*p.m*p.m≤p.work)
    (hU : factorMemoryMatrix p.m s.memory (rangeU p.work p.m)=U)
    (storage : StorageInvariant s) :
    let t := runFrom splitProgram A tape s (17*(p.m*p.m)+6)
    SplitCallFrame s t ∧ t.pc=5640 ∧
      factorMemoryMatrix p.m t.memory p.basis=U.conjTranspose ∧
      ∀a,a<p.basis ∨ p.basis+2*p.m*p.m≤a→t.memory a=s.memory a := by
  let e := adjointEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have valid := storage
  simp only [StorageInvariant,hp] at valid
  have ret := AdjointVM.adjoint_entry_matrix_disjoint A tape src b (rangeU p.work p.m) p.basis
    rfl hs hp hn3 hn4 hn5 hb (Or.inr (by dsimp [rangeU];nlinarith))
    (fun i j=>valid.2.2 _)
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [adjoint_embedding_reals];have h:i.val<3:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [adjoint_embedding_naturals];have h:i.val<14:=i.isLt;omega
  have f := split_call_frame e lowR lowN 40 5 rfl (fun _ h=>h) A tape s (17*(p.m*p.m)+6) hpc
    ⟨ret.1,ret.2.1,ret.2.2.1.trans hp.symm,ret.2.2.2.1⟩
  refine ⟨f.1,f.2.1,?_,?_⟩
  · rw [f.2.2.1]
    funext i j
    exact (ret.2.2.2.2.1 i j).trans (congrArg star (congrFun (congrFun hU j) i))
  · intro a ha
    rw [f.2.2.1]
    exact ret.2.2.2.2.2 a (by simpa only [Nat.mul_assoc] using ha)

theorem split_adjoint_finish {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (hpc : s.pc=5640) (hs : s.status=.running) :
    runFrom splitProgram A tape s 1={s with pc:=5999} := by
  simp [runFrom,transition,hpc,hs,adjoint_return]

#print axioms split_adjoint_call
#print axioms split_adjoint_finish
end SchurFormal.LocalSplitVM
