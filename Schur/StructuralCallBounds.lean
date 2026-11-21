module
public import Schur.FillBounds
public import Schur.CopyBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem linked_fill_natural_bounds {Q : Program}
    (e : SubroutineEmbedding FillVM.fillProgram Q)
    (hactive:∀pc,pc≠10 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (count base M : ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hc:s.naturals (e.naturals 3)=count) (hb:s.naturals (e.naturals 4)=base)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:base+count≤M) :
    (∀t,t≤4*count+3 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^4)) ∧
    ∀r,(runFrom Q A tape s (4*count+3)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hRun:=FillVM.fill_steps A tape src count base rfl hs hc hb
  have hStatus:(runFrom FillVM.fillProgram A tape src (4*count+3)).status=.running:=by
    rw [hRun,(FillVM.fillAfter_frame src count base).2.2.2]
    exact hs
  constructor
  · apply subroutine_prefix_naturals_bound e 10 4 rfl hactive A tape s (4*count+3)
      (M^(2^4)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact FillVM.fill_prefix_naturals A tape src count base M rfl hs hc hb hM hsrcNat hend
  · apply subroutine_return_naturals_bound e 10 4 rfl hactive A tape s (4*count+3)
      M hpc hStatus hNat
    rw [hRun]
    exact FillVM.loopAfter_naturals (FillVM.setupAfter src) count base 0 count M
      (FillVM.setupAfter_naturals src M hM hsrcNat) (by omega) hend

theorem linked_copy_natural_bounds {Q : Program}
    (e : SubroutineEmbedding CopyVM.copyProgram Q)
    (hactive:∀pc,pc≠40 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (c : CopyVM.Config) (M : ℕ)
    (hpc:s.pc=e.labels 0)
    (hInputs:CopyVM.Inputs (projectState e.toRegisterEmbedding 0 s) c)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hstride:c.targetCol+c.cols≤c.targetStride)
    (hend:c.target+2*c.targetStride*(c.targetRow+c.rows)≤M) :
    (∀t,t≤(20*c.cols+4)*c.rows+5 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^20)) ∧
    ∀r,(runFrom Q A tape s ((20*c.cols+4)*c.rows+5)).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hRun:=CopyVM.copy_steps A tape src c hInputs rfl
  have hStatus:(runFrom CopyVM.copyProgram A tape src ((20*c.cols+4)*c.rows+5)).status=.running:=by
    rw [hRun,(CopyVM.copyAfter_frame src c).2.2.2]
    exact hInputs.status
  constructor
  · apply subroutine_prefix_naturals_bound e 40 6 rfl hactive A tape s ((20*c.cols+4)*c.rows+5)
      (M^(2^20)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact CopyVM.copy_prefix_naturals A tape src c M hInputs rfl hM hsrcNat hstride hend
  · apply subroutine_return_naturals_bound e 40 6 rfl hactive A tape s ((20*c.cols+4)*c.rows+5)
      M hpc hStatus hNat
    rw [hRun]
    have hrows:c.rows≤M:=by rw [←hInputs.rows];exact hsrcNat 3
    have hcols:c.cols≤M:=by rw [←hInputs.cols];exact hsrcNat 4
    exact CopyVM.rowsAfter_naturals (CopyVM.setupAfter src) c 0 c.rows M
      (CopyVM.setupAfter_naturals src M hM hsrcNat) (by omega) hrows hcols hstride hend

end SchurFormal.Operational

