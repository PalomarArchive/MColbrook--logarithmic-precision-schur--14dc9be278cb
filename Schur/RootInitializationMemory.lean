module
public import Schur.RootInitializationKernel
public import Schur.CellStorage
public section
namespace SchurFormal.RootInitializationVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem root_memory_before_cells (memory:ℕ→BinaryFloat)
    (b n basis markers cells a:ℕ) (ax ay:BinaryFloat)
    (hmark:cells+4≤markers) (ha:a<cells):
    rootInitializedMemory memory b n basis markers cells ax ay a=
      if ∃i,i<n ∧ a=basis+2*(n+1)*i then roundBits b 1 else memory a:=by
  have h0:a≠cells:=by omega
  have h1:a≠cells+1:=by omega
  have h2:a≠cells+2:=by omega
  have h3:a≠cells+3:=by omega
  have hm:a≠markers:=by omega
  simp [rootInitializedMemory,Function.update_apply,h0,h1,h2,h3,hm]

theorem root_memory_identity (memory:ℕ→BinaryFloat)
    (b n basis markers cells:ℕ) (ax ay:BinaryFloat) (hb:2≤b)
    (hbase:basis+2*n*n≤cells) (hmark:cells+4≤markers)
    (hzero:∀a,basis≤a → a<basis+2*n*n → realValue (memory a)=0):
    QRFactorVM.factorMemoryMatrix n (rootInitializedMemory memory b n basis markers cells ax ay) basis=1:=by
  classical
  let filled:=fun a=>if ∃i,i<n ∧ a=basis+2*(n+1)*i then roundBits b 1 else memory a
  have hone:realValue (roundBits b 1)=1:=by simpa using roundBits_exact_powerTwo b hb 0
  have hf:=QRFactorVM.factor_identity_memory n basis memory filled (roundBits b 1) hone hzero (fun _=>rfl)
  rw [←hf]
  funext i j
  have ha:=MultiplyVM.address_bounds (base:=basis) i.isLt j.isLt
  apply Complex.ext
  · change realValue (rootInitializedMemory memory b n basis markers cells ax ay
        (MultiplyVM.address basis n i.val j.val))=realValue (filled (MultiplyVM.address basis n i.val j.val))
    rw [root_memory_before_cells memory b n basis markers cells _ ax ay hmark (by omega)]
  · change realValue (rootInitializedMemory memory b n basis markers cells ax ay
        (MultiplyVM.address basis n i.val j.val+1))=realValue (filled (MultiplyVM.address basis n i.val j.val+1))
    rw [root_memory_before_cells memory b n basis markers cells _ ax ay hmark (by omega)]

theorem root_memory_cell (memory:ℕ→BinaryFloat)
    (b n basis markers cells:ℕ) (ax ay:BinaryFloat):
    CellStorage.storedCell (rootInitializedMemory memory b n basis markers cells ax ay) cells 0=
      ⟨realValue (roundBits b (realValue ax-4)),realValue (roundBits b (realValue ax+4)),
        realValue (roundBits b (realValue ay-4)),realValue (roundBits b (realValue ay+4))⟩:=by
  simp [CellStorage.storedCell,rootInitializedMemory,Function.update_apply]

theorem root_memory_grid_cell (memory:ℕ→BinaryFloat)
    (b n basis markers cells H m:ℕ) (ax ay:BinaryFloat) (jx jy:Fin (2^m))
    (hb:2≤b) (hH:1≤H) (hsize:H+m+4≤b)
    (hx:realValue ax=8*(2:ℝ)^(-(H:ℤ))*((jx.val:ℝ)/(2:ℝ)^m))
    (hy:realValue ay=8*(2:ℝ)^(-(H:ℤ))*((jy.val:ℝ)/(2:ℝ)^m)):
    CellStorage.storedCell (rootInitializedMemory memory b n basis markers cells ax ay) cells 0=
      CellSubdivision.rootCell (realValue ax) (realValue ay):=by
  rw [root_memory_cell]
  have xlo:=roundBits_exact_root_endpoint b H m hb hH hsize jx false
  have xhi:=roundBits_exact_root_endpoint b H m hb hH hsize jx true
  have ylo:=roundBits_exact_root_endpoint b H m hb hH hsize jy false
  have yhi:=roundBits_exact_root_endpoint b H m hb hH hsize jy true
  simp only [Bool.false_eq_true,ite_false,ite_true] at xlo xhi ylo yhi
  simp only [CellSubdivision.rootCell,hx,hy,xlo,xhi,ylo,yhi]

theorem root_memory_marker (memory:ℕ→BinaryFloat)
    (b n basis markers cells:ℕ) (ax ay:BinaryFloat) (hmark:cells+4≤markers):
    rootInitializedMemory memory b n basis markers cells ax ay markers=roundBits b 1:=by
  have h0:markers≠cells:=by omega
  have h1:markers≠cells+1:=by omega
  have h2:markers≠cells+2:=by omega
  have h3:markers≠cells+3:=by omega
  simp [rootInitializedMemory,Function.update_apply,h0,h1,h2,h3]

end SchurFormal.RootInitializationVM
