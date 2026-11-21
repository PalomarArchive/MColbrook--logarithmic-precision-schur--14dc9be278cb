module
public import Schur.LocalSplitRankCall
public import Schur.TraceRankControllerExecution
public import Schur.TraceRankControllerNatural
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_rank_bounded_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b base : ℕ) (C : Matrix (Fin m) (Fin m) ℂ)
    (hb : 2≤b) (hm : 2*m+1<2^b)
    (hpc : s.pc=3100) (hs : s.status=.running) (hp : s.precision=some b)
    (horder : s.naturals 3=m) (hbase : s.naturals 4=base)
    (hC : factorMemoryMatrix m s.memory base=C)
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hcap : base+2*m*m+1≤M) (hmcap : m+2≤M) :
    ∃steps,steps≤13*m+40 ∧
      SplitCallFrame s (runFrom splitProgram A tape s steps) ∧
      (runFrom splitProgram A tape s steps).pc=3174 ∧
      splitRankResult (runFrom splitProgram A tape s steps)=
        TraceRankControllerVM.boundedRank m (TraceRank.traceRank b m (RoundedSum.roundedTrace b C)) ∧
      (runFrom splitProgram A tape s steps).naturals 8≤1 ∧
      (runFrom splitProgram A tape s steps).memory=s.memory ∧
      (∀r,(runFrom splitProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom splitProgram A tape s u).naturals r≤M) := by
  let e := rankEmbedding
  let src := projectState e.toRegisterEmbedding 0 s
  obtain ⟨steps,hsteps,pc,status,value,flag,memory,precision,bits,sourceNat,sourceThrough⟩ :=
    TraceRankControllerVM.trace_rank_entry_natural_bounds A tape src b base C hb hm rfl hs hp horder hbase
      (fun i j=>congrFun (congrFun hC i) j) M hM (fun r=>hNat (e.naturals r)) hcap hmcap
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [rank_embedding_reals];have h:i.val<11:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [rank_embedding_naturals];have h:i.val<11:=i.isLt;omega
  have f := split_call_frame e lowR lowN 74 0 TraceRankControllerVM.rank_program_return
    (fun _ h=>h) A tape s steps hpc ⟨pc,status,precision,bits⟩
  have h8 : (runFrom splitProgram A tape s steps).naturals 8=
      (runFrom TraceRankControllerVM.rankProgram A tape src steps).naturals 8 := f.2.2.2 8
  have h9 : (runFrom splitProgram A tape s steps).naturals 9=
      (runFrom TraceRankControllerVM.rankProgram A tape src steps).naturals 9 := f.2.2.2 9
  have through:=subroutine_prefix_naturals_bound e 74 0 TraceRankControllerVM.rank_program_return
    (fun _ h=>h) A tape s steps M hpc status hNat sourceThrough
  have endNat:=subroutine_return_naturals_bound e 74 0 TraceRankControllerVM.rank_program_return
    (fun _ h=>h) A tape s steps M hpc status hNat sourceNat
  refine ⟨steps,hsteps,f.1,f.2.1,?_,h8.trans_le flag,f.2.2.1.trans memory,endNat,through⟩
  simpa only [splitRankResult,TraceRankControllerVM.controllerRankResult,h8,h9] using value

#print axioms split_rank_bounded_call
end SchurFormal.LocalSplitVM
