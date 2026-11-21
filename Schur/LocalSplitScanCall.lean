module
public import Schur.LocalSplitContext
public import Schur.MatrixMagnitudeMatrix
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

inductive SplitScanKind where
  | projector | sample | product | left | triangular

@[expose] def splitScanEmbedding : SplitScanKind→SubroutineEmbedding MagnitudeScanVM.scanProgram splitProgram
  | .projector=>scanPEmbedding | .sample=>scanOEmbedding | .product=>scanAEmbedding
  | .left=>scanUEmbedding | .triangular=>scanREmbedding

theorem split_scan_reals (kind : SplitScanKind) (i : Fin MagnitudeScanVM.scanProgram.realRegisters) :
    ((splitScanEmbedding kind).reals i).val=i.val := by
  cases kind <;> change 0+i.val=i.val <;> omega
theorem split_scan_naturals (kind : SplitScanKind) (i : Fin (MagnitudeScanVM.scanProgram.extraNaturals+3)) :
    ((splitScanEmbedding kind).naturals i).val=i.val := by
  cases kind <;> change 0+i.val=i.val <;> omega
theorem split_scan_active (kind : SplitScanKind) (pc : Fin (MagnitudeScanVM.scanProgram.extraLabels+1))
    (hpc : pc≠12) : (splitScanEmbedding kind).active pc := by
  cases kind <;> exact hpc

theorem split_scan_call {n cap m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (kind : SplitScanKind) (base : ℕ) (R : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hpc : s.pc=(splitScanEmbedding kind).labels 0) (hs : s.status=.running)
    (hcount : s.naturals 3=2*m*m) (hbase : s.naturals 4=base)
    (hlo : realValue (s.reals 0)=-(R^100/4)) (hhi : realValue (s.reals 1)=R^100/4)
    (hC : factorMemoryMatrix m s.memory base=C) :
    ∃steps,steps≤12*m*m+5 ∧
      SplitCallFrame s (runFrom splitProgram A tape s steps) ∧
      (runFrom splitProgram A tape s steps).pc=(splitScanEmbedding kind).labels 12 ∧
      (runFrom splitProgram A tape s steps).naturals 9=(if matrixMagnitudeSafe R C then 0 else 1) ∧
      (runFrom splitProgram A tape s steps).memory=s.memory := by
  let e := splitScanEmbedding kind
  let src := projectState e.toRegisterEmbedding 0 s
  have n3 : e.naturals 3=(3:Fin 192) := Fin.ext (split_scan_naturals kind 3)
  have n4 : e.naturals 4=(4:Fin 192) := Fin.ext (split_scan_naturals kind 4)
  have n9 : e.naturals 9=(9:Fin 192) := Fin.ext (split_scan_naturals kind 9)
  have r0 : e.reals 0=(0:Fin 192) := Fin.ext (split_scan_reals kind 0)
  have r1 : e.reals 1=(1:Fin 192) := Fin.ext (split_scan_reals kind 1)
  obtain ⟨steps,hsteps,pc,status,flag,memory,precision,bits,active⟩ :=
    MagnitudeScanVM.scan_matrix_return A tape src base R C rfl hs
      (by change s.naturals (e.naturals 3)=_;rw [n3];exact hcount)
      (by change s.naturals (e.naturals 4)=_;rw [n4];exact hbase)
      (by change realValue (s.reals (e.reals 0))=_;rw [r0];exact hlo)
      (by change realValue (s.reals (e.reals 1))=_;rw [r1];exact hhi)
      (fun i j=>congrFun (congrFun hC i) j)
  have lowR : ∀i,(e.reals i).val<64 := by
    intro i;rw [split_scan_reals];have h:i.val<3:=i.isLt;omega
  have lowN : ∀i,(e.naturals i).val<128 := by
    intro i;rw [split_scan_naturals];have h:i.val<10:=i.isLt;omega
  have f := split_call_frame e lowR lowN 12 0 rfl (split_scan_active kind) A tape s steps hpc
    ⟨pc,status,precision,bits⟩
  refine ⟨steps,hsteps,f.1,f.2.1,?_,f.2.2.1.trans memory⟩
  exact (show (runFrom splitProgram A tape s steps).naturals 9=
    (runFrom MagnitudeScanVM.scanProgram A tape src steps).naturals 9 by
      simpa only [n9] using f.2.2.2 9).trans flag

#print axioms split_scan_reals
#print axioms split_scan_naturals
#print axioms split_scan_active
#print axioms split_scan_call
end SchurFormal.LocalSplitVM
