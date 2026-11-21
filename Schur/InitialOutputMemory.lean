module
public import Schur.OutputCopy
public import Schur.StridedFillProgram
public section
namespace SchurFormal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

@[expose] noncomputable def initialOutputMemory
    (memory : ℕ → BinaryFloat) (base n : ℕ) (zero one : BinaryFloat) :
    ℕ → BinaryFloat := by
  classical
  exact fun addr=>
    if ∃ k,k<n ∧ addr=base+4*(n+1)*k then one
    else if base≤addr ∧ addr<base+4*n*n then zero else memory addr

theorem output_diagonal_address {n : ℕ} (base : ℕ) (i j : Fin n) (e : Fin 4) :
    (∃ k,k<n ∧ base+4*(n*i.val+j.val)+e.val=base+4*(n+1)*k) ↔
      e.val=0 ∧ i=j := by
  constructor
  · rintro ⟨k,hk,haddr⟩
    have haddr' : base+4*(n*i.val+j.val)+e.val=base+4*((n+1)*k) := by
      nlinarith [haddr]
    have he:=e.isLt
    have he0:e.val=0:=by omega
    have hflat : n*i.val+j.val=n*k+k := by nlinarith [haddr']
    obtain ⟨hi,hj⟩:=MultiplyVM.flatIndex_injective j.isLt hk hflat
    exact ⟨he0,Fin.ext (by omega)⟩
  · rintro ⟨he,hij⟩
    subst j
    exact ⟨i.val,i.isLt,by rw [he];ring⟩

theorem initialOutputMemory_component {n : ℕ} (memory : ℕ → BinaryFloat)
    (base : ℕ) (zero one : BinaryFloat) (hz : realValue zero=0) (ho : realValue one=1)
    (i j : Fin n) (e : Fin 4) :
    realValue (initialOutputMemory memory base n zero one
      (base+4*(n*i.val+j.val)+e.val))=
      if e.val=0 ∧ i=j then 1 else 0 := by
  classical
  have hf:=MultiplyVM.flatIndex_lt i.isLt j.isLt
  have he:=e.isLt
  have hRange : base≤base+4*(n*i.val+j.val)+e.val ∧
      base+4*(n*i.val+j.val)+e.val<base+4*n*n := by
    have hCount:4*n*n=4*(n*n):=by ring
    rw [hCount]
    constructor <;> omega
  simp only [initialOutputMemory,output_diagonal_address]
  split_ifs <;> simp_all

theorem initialOutputMemory_matrices {n : ℕ} (memory : ℕ → BinaryFloat)
    (base : ℕ) (zero one : BinaryFloat) (hz : realValue zero=0) (ho : realValue one=1) :
    outputMatrix (initialOutputMemory memory base n zero one) base n 0=1 ∧
      outputMatrix (initialOutputMemory memory base n zero one) base n 1=0 := by
  classical
  let M:=initialOutputMemory memory base n zero one
  have haddr (i j : Fin n) (s e : ℕ) :
      MultiplyVM.address base 2 (n*i.val+j.val) s+e=
        base+4*(n*i.val+j.val)+(2*s+e) := by
    dsimp [MultiplyVM.address]
    ring
  constructor
  · funext i j
    apply Complex.ext
    · change realValue (M (MultiplyVM.address base 2 (n*i.val+j.val) 0))=
        ((1 : Matrix (Fin n) (Fin n) ℂ) i j).re
      rw [show MultiplyVM.address base 2 (n*i.val+j.val) 0=
        base+4*(n*i.val+j.val)+0 by simpa using haddr i j 0 0]
      by_cases hij:i=j <;> simpa [Matrix.one_apply,hij,M] using
        initialOutputMemory_component memory base zero one hz ho i j (0 : Fin 4)
    · change realValue (M (MultiplyVM.address base 2 (n*i.val+j.val) 0+1))=
        ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im
      rw [haddr]
      by_cases hij:i=j <;> simpa [Matrix.one_apply,hij,M] using
        initialOutputMemory_component memory base zero one hz ho i j (1 : Fin 4)
  · funext i j
    apply Complex.ext
    · change realValue (M (MultiplyVM.address base 2 (n*i.val+j.val) 1))=0
      rw [show MultiplyVM.address base 2 (n*i.val+j.val) 1=
        base+4*(n*i.val+j.val)+2 by simpa using haddr i j 1 0]
      simpa using initialOutputMemory_component memory base zero one hz ho i j (2 : Fin 4)
    · change realValue (M (MultiplyVM.address base 2 (n*i.val+j.val) 1+1))=0
      rw [haddr]
      simpa using initialOutputMemory_component memory base zero one hz ho i j (3 : Fin 4)

theorem stridedFill_initialOutputMemory (s : MachineState StridedFillVM.stridedFillProgram)
    (memory : ℕ → BinaryFloat) (base n : ℕ) (zero one : BinaryFloat)
    (hreal : s.reals 0=one)
    (hmem : ∀ addr,s.memory addr=
      if base≤addr ∧ addr<base+4*n*n then zero else memory addr) :
    (StridedFillVM.fillAfter s n base (4*(n+1))).memory=
      initialOutputMemory memory base n zero one := by
  classical
  funext addr
  rw [StridedFillVM.fillAfter_memory,hreal]
  simp only [initialOutputMemory,hmem]

end SchurFormal
