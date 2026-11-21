module
public import Schur.BFSLevelSuffixFrame
public import Schur.MatrixMagnitudeMatrix
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

inductive SuffixGuardSite where
  | frame | basis | left | raw

@[expose] def suffixGuardEmbedding (k : LocalSplitKernel) : SuffixGuardSite→
    SubroutineEmbedding MagnitudeScanVM.scanProgram (levelProgram k)
  | .frame=>guardYEmbedding k
  | .basis=>guardQEmbedding k
  | .left=>guardLeftEmbedding k
  | .raw=>guardRawEmbedding k

theorem suffixGuardEmbedding_naturals (k : LocalSplitKernel) (site : SuffixGuardSite)
    (i : Fin (MagnitudeScanVM.scanProgram.extraNaturals+3)) :
    ((suffixGuardEmbedding k site).naturals i).val=32+i.val := by cases site <;> rfl

theorem suffixGuardEmbedding_reals (k : LocalSplitKernel) (site : SuffixGuardSite)
    (i : Fin MagnitudeScanVM.scanProgram.realRegisters) :
    ((suffixGuardEmbedding k site).reals i).val=16+i.val := by cases site <;> rfl

theorem suffix_guard_call {inputOrder cap m : ℕ}
    (k : LocalSplitKernel) (site : SuffixGuardSite)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState (levelProgram k)) (base : ℕ) (R : ℝ) (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=(suffixGuardEmbedding k site).labels 0) (hs : s.status=.running)
    (hc : s.naturals 35=2*m*m) (hb : s.naturals 36=base)
    (hlo : realValue (s.reals 16)=-(R^100/4)) (hhi : realValue (s.reals 17)=R^100/4)
    (hmem : MultiplyVM.memoryMatrix m base s.memory=C) :
    ∃steps≤12*m*m+5,
      let result:=runFrom (levelProgram k) A tape s steps
      SuffixCallFrame k s result ∧ result.pc=(suffixGuardEmbedding k site).labels 12 ∧
      result.naturals 41=(if matrixMagnitudeSafe R C then 0 else 1) ∧ result.memory=s.memory := by
  let e:=suffixGuardEmbedding k site
  let src:=projectState e.toRegisterEmbedding 0 s
  have e3 : e.naturals 3=35:=by cases site <;> rfl
  have e4 : e.naturals 4=36:=by cases site <;> rfl
  have e9 : e.naturals 9=41:=by cases site <;> rfl
  have e0 : e.reals 0=16:=by cases site <;> rfl
  have e1 : e.reals 1=17:=by cases site <;> rfl
  obtain ⟨steps,hsteps,pc,status,flag,memory,precision,bits,_⟩:=MagnitudeScanVM.scan_matrix_return A tape src base R C rfl hs
    (by simpa only [src,projectState,e3] using hc) (by simpa only [src,projectState,e4] using hb)
    (by simpa only [src,projectState,e0] using hlo) (by simpa only [src,projectState,e1] using hhi)
    (fun i j=>congrFun (congrFun hmem i) j)
  have frame:=suffix_call_frame k e
    (by intro i;rw [suffixGuardEmbedding_reals];have hi:=i.isLt;change i.val<3 at hi;omega)
    (by intro i;rw [suffixGuardEmbedding_naturals];have hi:=i.isLt;change i.val<10 at hi;omega)
    12 0 rfl (by intro pc hp;cases site <;>exact hp) A tape s steps hpc ⟨pc,status,precision,bits⟩
  refine ⟨steps,hsteps,frame.1,frame.2.1,?_,?_⟩
  · rw [←e9,frame.2.2.2 9]
    exact flag
  · exact frame.2.2.1.trans memory

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
