module
public import Schur.LocalSplitContext
public import Schur.InitialShiftKernel
public import Schur.InitialShiftNaturalLoops
public import Schur.NativeSubroutineBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_shift_bounded_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData)
    (C : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hpc : s.pc=300) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=p.m) (hh : s.naturals 4=if p.horizontal then 1 else 0)
    (hi : s.naturals 5=p.input) (ho : s.naturals 6=p.work)
    (hc : realValue (s.reals 0)=p.cut)
    (hC : factorMemoryMatrix p.m s.memory p.input=C)
    (hsep : p.input+2*p.m*p.m≤p.work)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hroom : p.work+2*p.m*p.m≤M) :
    let t := runFrom splitProgram A tape s (19*p.m*p.m+4*p.m+7)
    SplitCallFrame s t ∧ t.pc=334 ∧
      factorMemoryMatrix p.m t.memory p.work=roundedInitialShift b p.horizontal C p.cut ∧
      (∀a,a<p.work ∨ p.work+2*p.m*p.m≤a→t.memory a=s.memory a) ∧
      (∀r,t.naturals r≤M) ∧
      (∀u,u≤19*p.m*p.m+4*p.m+7→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^20)) := by
  let e := shiftEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  have ret := InitialShiftVM.shift_matrix_return A tape src b p.horizontal p.input p.work C p.cut
    rfl hs hp hm hh hi ho (fun i j=>congrFun (congrFun hC i) j) hc hsep
  have hLowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [shift_embedding_reals];have h:i.val<5:=i.isLt;omega
  have hLowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [shift_embedding_naturals];have h:i.val<14:=i.isLt;omega
  have f := split_call_frame e hLowR hLowN 34 0 rfl (fun _ h=>h) A tape s
    (19*p.m*p.m+4*p.m+7) hpc ⟨ret.1,ret.2.1,ret.2.2.2.1,ret.2.2.2.2.1⟩
  have sourceBounds:=InitialShiftVM.shift_entry_natural_bounds A tape src b p.m p.horizontal p.input p.work M
    rfl hs hp hm hh hi ho hM (fun r=>hNat (e.naturals r)) hroom
  have through:=subroutine_prefix_naturals_bound e 34 0 rfl (fun _ h=>h) A tape s
    (19*p.m*p.m+4*p.m+7) (M^(2^20)) hpc ret.2.1
    (fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)) sourceBounds.2
  have endNat:=subroutine_return_naturals_bound e 34 0 rfl (fun _ h=>h) A tape s
    (19*p.m*p.m+4*p.m+7) M hpc ret.2.1 hNat sourceBounds.1
  refine ⟨f.1,f.2.1,?_,?_,endNat,through⟩
  · rw [f.2.2.1]
    funext i j
    exact ret.2.2.1 i j
  · intro a ha
    rw [f.2.2.1]
    exact ret.2.2.2.2.2.2 a ha

#print axioms split_shift_bounded_call
end SchurFormal.LocalSplitVM
