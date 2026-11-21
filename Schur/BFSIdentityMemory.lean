module
public import Schur.MatrixMultiplyKernel
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational MultiplyVM
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

@[expose] noncomputable def identityMemory (memory : ℕ→BinaryFloat)
    (base m : ℕ) (zero one : BinaryFloat) : ℕ→BinaryFloat := fun addr=>
  if ∃j,j<m ∧ addr=base+(m+1)*2*j then one
  else if base≤addr ∧ addr<base+2*m*m then zero else memory addr

theorem identity_diagonal_address {m : ℕ} (base : ℕ) (i j : Fin m) (e : Fin 2) :
    (∃k,k<m ∧ base+2*(m*i.val+j.val)+e.val=base+(m+1)*2*k) ↔ e.val=0 ∧ i=j := by
  constructor
  · rintro ⟨k,hk,haddr⟩
    have haddr' : base+2*(m*i.val+j.val)+e.val=base+2*((m+1)*k) := by nlinarith [haddr]
    have he := e.isLt
    have he0 : e.val=0 := by omega
    have hflat : m*i.val+j.val=m*k+k := by nlinarith [haddr']
    obtain ⟨hi,hj⟩ := flatIndex_injective j.isLt hk hflat
    exact ⟨he0,Fin.ext (by omega)⟩
  · rintro ⟨he,hij⟩
    subst j
    exact ⟨i.val,i.isLt,by rw [he]; ring⟩

theorem identityMemory_component {m : ℕ} (memory : ℕ→BinaryFloat) (base : ℕ)
    (zero one : BinaryFloat) (hz : realValue zero=0) (ho : realValue one=1)
    (i j : Fin m) (e : Fin 2) :
    realValue (identityMemory memory base m zero one (base+2*(m*i.val+j.val)+e.val))=
      if e.val=0 ∧ i=j then 1 else 0 := by
  have hf := flatIndex_lt i.isLt j.isLt
  have he := e.isLt
  have hRange : base≤base+2*(m*i.val+j.val)+e.val ∧
      base+2*(m*i.val+j.val)+e.val<base+2*m*m := by
    have hCount : 2*m*m=2*(m*m) := by ring
    rw [hCount]
    constructor <;> omega
  simp only [identityMemory,identity_diagonal_address]
  split_ifs <;> simp_all

theorem identityMemory_matrix {m : ℕ} (memory : ℕ→BinaryFloat) (base : ℕ)
    (zero one : BinaryFloat) (hz : realValue zero=0) (ho : realValue one=1) :
    memoryMatrix m base (identityMemory memory base m zero one)=1 := by
  funext i j
  apply Complex.ext
  · change realValue (identityMemory memory base m zero one (address base m i.val j.val))=
      ((1 : Matrix (Fin m) (Fin m) ℂ) i j).re
    have hAddr : address base m i.val j.val=base+2*(m*i.val+j.val)+0 := by dsimp [address]; omega
    rw [hAddr]
    by_cases hij : i=j <;> simpa [Matrix.one_apply,hij] using
      identityMemory_component memory base zero one hz ho i j 0
  · change realValue (identityMemory memory base m zero one (address base m i.val j.val+1))=
      ((1 : Matrix (Fin m) (Fin m) ℂ) i j).im
    have hAddr : address base m i.val j.val+1=base+2*(m*i.val+j.val)+1 := by dsimp [address]; omega
    rw [hAddr]
    by_cases hij : i=j <;> simpa [Matrix.one_apply,hij] using
      identityMemory_component memory base zero one hz ho i j 1

theorem identityMemory_outside (memory : ℕ→BinaryFloat) (base m addr : ℕ) (zero one : BinaryFloat)
    (haddr : addr<base ∨ base+2*m*m≤addr) :
    identityMemory memory base m zero one addr=memory addr := by
  have hDiag : ¬∃j,j<m ∧ addr=base+(m+1)*2*j := by
    rintro ⟨j,hj,rfl⟩
    have hf := flatIndex_lt hj hj
    have hAddr : base+(m+1)*2*j=base+2*(m*j+j) := by ring
    have hCount : base+2*m*m=base+2*(m*m) := by ring
    rw [hAddr,hCount] at haddr
    omega
  simp only [identityMemory,ite_eq_right hDiag]
  rw [ite_eq_right (by rcases haddr with haddr|haddr <;> omega)]

end SchurFormal.BFSLevelVM
