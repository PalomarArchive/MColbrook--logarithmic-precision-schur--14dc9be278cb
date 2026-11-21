module
public import Schur.RootInitializationMemory
public import Schur.BFSPhysicalPartition
public section
namespace SchurFormal.RootInitializationVM
open Operational SubdivisionValue CellSubdivision BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem root_memory_singleton_partition (memory:ℕ→BinaryFloat)
    (b n basis markers cells H m:ℕ) (ax ay:BinaryFloat) (jx jy:Fin (2^m))
    (hn:0<n) (hb:2≤b) (hH:1≤H) (hsize:H+m+4≤b)
    (hbase:basis+2*n*n≤cells) (hmark:cells+4≤markers)
    (hend:realValue (memory (markers+n))≠0)
    (hzero:∀i,0 < i → i < n → realValue (memory (markers+i))=0)
    (hx:realValue ax=8*(2:ℝ)^(-(H:ℤ))*((jx.val:ℝ)/(2:ℝ)^m))
    (hy:realValue ay=8*(2:ℝ)^(-(H:ℤ))*((jy.val:ℝ)/(2:ℝ)^m)):
    PhysicalPartition (rootInitializedMemory memory b n basis markers cells ax ay) n markers cells
      [⟨n,rootCell (realValue ax) (realValue ay)⟩]:=by
  let node:BlockNode:=⟨n,rootCell (realValue ax) (realValue ay)⟩
  have hone:realValue (roundBits b 1)=1:=by simpa using roundBits_exact_powerTwo b hb 0
  have hframe (i:ℕ) (hi:0 < i):
      rootInitializedMemory memory b n basis markers cells ax ay (markers+i)=memory (markers+i):=by
    apply rootInitializedMemory_outside
    · right;nlinarith
    · omega
    · right;omega
  constructor
  · intro next hm
    simp only [List.mem_singleton] at hm
    subst next
    exact hn
  · simp
  · intro i hi
    by_cases hi0:i=0
    · subst i
      rw [Nat.add_zero,root_memory_marker memory b n basis markers cells ax ay hmark,hone]
      simp [partitionMarker,boundaryMarker,rowBlockStart,hn]
    · rw [hframe i (by omega)]
      by_cases hin:i=n
      · subst i
        simp [hend,partitionMarker]
      · have hit:i<n:=by omega
        rw [hzero i (by omega) hit]
        simp [partitionMarker,boundaryMarker,rowBlockStart,hin,hit,Ne.symm hi0]
  · change CellStorage.storedCell _ cells 0=rootCell (realValue ax) (realValue ay) ∧ True
    exact ⟨root_memory_grid_cell memory b n basis markers cells H m ax ay jx jy hb hH hsize hx hy,trivial⟩

end SchurFormal.RootInitializationVM
