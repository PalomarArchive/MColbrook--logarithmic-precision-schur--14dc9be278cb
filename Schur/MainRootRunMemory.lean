module
public import Schur.RootInitializationPartition
public section
namespace SchurFormal.MainVM
open Operational RootInitializationVM BFSPhysical CellSubdivision
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem root_with_sentinel_identity (memory:ℕ→BinaryFloat)
    (b n basis markers cells:ℕ) (ax ay:BinaryFloat) (hb:2≤b)
    (hbase:basis+2*n*n≤cells) (hmark:cells+4≤markers)
    (hzero:∀a,basis≤a → a < basis+2*n*n → realValue (memory a)=0):
    QRFactorVM.factorMemoryMatrix n (rootInitializedMemory
      (Function.update memory (markers+n) (roundBits b 1)) b n basis markers cells ax ay) basis=1:=by
  apply root_memory_identity _ b n basis markers cells ax ay hb hbase hmark
  intro a ha hlo
  have different:a≠markers+n:=by omega
  simpa only [Function.update_apply,if_neg different] using hzero a ha hlo

theorem root_with_sentinel_partition (memory:ℕ→BinaryFloat)
    (b n basis markers cells H m:ℕ) (ax ay:BinaryFloat) (jx jy:Fin (2^m))
    (hn:0<n) (hb:2≤b) (hH:1≤H) (hsize:H+m+4≤b)
    (hbase:basis+2*n*n≤cells) (hmark:cells+4≤markers)
    (hzero:∀i,0 < i → i < n → realValue (memory (markers+i))=0)
    (hx:realValue ax=8*(2:ℝ)^(-(H:ℤ))*((jx.val:ℝ)/(2:ℝ)^m))
    (hy:realValue ay=8*(2:ℝ)^(-(H:ℤ))*((jy.val:ℝ)/(2:ℝ)^m)):
    PhysicalPartition (rootInitializedMemory
      (Function.update memory (markers+n) (roundBits b 1)) b n basis markers cells ax ay)
      n markers cells [⟨n,rootCell (realValue ax) (realValue ay)⟩]:=by
  apply root_memory_singleton_partition _ b n basis markers cells H m ax ay jx jy hn hb hH hsize hbase hmark
  · have one:realValue (roundBits b 1)=1:=by simpa using roundBits_exact_powerTwo b hb 0
    simp only [Function.update_apply,ite_true,one]
    norm_num
  · intro i hi hit
    have different:markers+i≠markers+n:=by omega
    simpa only [Function.update_apply,if_neg different] using hzero i hi hit
  · exact hx
  · exact hy

theorem root_with_sentinel_outside (memory:ℕ→BinaryFloat)
    (b n basis markers cells a:ℕ) (ax ay:BinaryFloat)
    (hb:a < basis ∨ basis+2*n*n≤a) (hm:a≠markers) (hs:a≠markers+n)
    (hc:a < cells ∨ cells+4≤a):
    rootInitializedMemory (Function.update memory (markers+n) (roundBits b 1))
      b n basis markers cells ax ay a=memory a:=by
  rw [rootInitializedMemory_outside _ b n basis markers cells a ax ay hb hm hc]
  simp only [Function.update_apply,if_neg hs]

end SchurFormal.MainVM
