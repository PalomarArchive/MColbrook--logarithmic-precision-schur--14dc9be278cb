module
public import Schur.QRFactorColumnMemory
public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.StridedFillVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem factor_identity_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (width base : ℕ)
    (hpc : s.pc=170) (hs : s.status=.running)
    (h3 : s.naturals 3=width) (h4 : s.naturals 4=base)
    (h5 : s.naturals 5=2*(width+1)) :
    let q := runFrom factorProgram A tape s (5*width+3)
    FactorCallFrame s q ∧ q.pc=180 ∧
      ∀ a,q.memory a=
        if ∃ j,j<width ∧ a=base+2*(width+1)*j then s.reals 0 else s.memory a := by
  let e := factorIdentityDiagonalEmbedding factorFallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := fill_steps A tape u width base (2*(width+1)) rfl hs h3 h4 h5
  have hm := fillAfter_frame u width base (2*(width+1))
  have hf := factor_call_transfer e (by decide)
    (by intro i;change 0+i.val=i.val;omega) 10 4 rfl (fun _ h => h)
    A tape s (5*width+3) hpc
    (by dsimp only;rw [he];exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩)
  exact ⟨hf.1,hf.2.1,fun a => by
    rw [hf.2.2.1,fill_program_memory A tape u width base (2*(width+1)) rfl hs h3 h4 h5 a]
    rfl⟩

theorem factor_diagonal_address_iff (width base : ℕ) (i j : Fin width) :
    (∃ k,k<width ∧ address base width i.val j.val=base+2*(width+1)*k) ↔ i=j := by
  constructor
  · rintro ⟨k,hk,he⟩
    have ha : base+2*(width+1)*k=address base width k k := by unfold address;ring
    rw [ha] at he
    have hjk := address_component_injective j.isLt hk (by decide : 0<2) (by decide : 0<2)
      (by simpa only [Nat.add_zero] using he)
    exact Fin.ext (hjk.1.trans hjk.2.1.symm)
  · intro he
    subst j
    exact ⟨i.val,i.isLt,by unfold address;ring⟩

theorem factor_imaginary_not_diagonal (width base : ℕ) (i j : Fin width) :
    ¬∃ k,k<width ∧ address base width i.val j.val+1=base+2*(width+1)*k := by
  rintro ⟨k,hk,he⟩
  have ha : base+2*(width+1)*k=address base width k k := by unfold address;ring
  rw [ha] at he
  have hi := address_component_injective j.isLt hk (by decide : 1<2) (by decide : 0<2)
    (by simpa only [Nat.add_zero] using he)
  omega

theorem factor_identity_memory (width base : ℕ) (before current : ℕ→BinaryFloat)
    (one : BinaryFloat) (hone : realValue one=1)
    (hzero : ∀ a,base≤a → a<base+2*width*width → realValue (before a)=0)
    (hm : ∀ a,current a=
      if ∃ j,j<width ∧ a=base+2*(width+1)*j then one else before a) :
    factorMemoryMatrix width current base=1 := by
  classical
  ext i j
  have hb := address_bounds (base:=base) i.isLt j.isLt
  have hr := hm (address base width i.val j.val)
  have hi := hm (address base width i.val j.val+1)
  simp only [factor_diagonal_address_iff] at hr
  rw [ite_eq_right (factor_imaginary_not_diagonal width base i j)] at hi
  change memoryComplex current base width i.val j.val=(1 : Matrix (Fin width) (Fin width) ℂ) i j
  rw [Matrix.one_apply]
  by_cases he : i=j
  · rw [ite_eq_left he]
    apply Complex.ext
    · change realValue (current (address base width i.val j.val))=1
      rw [hr,ite_eq_left he,hone]
    · change realValue (current (address base width i.val j.val+1))=0
      rw [hi,hzero _ (by omega) hb.2]
  · rw [ite_eq_right he]
    apply Complex.ext
    · change realValue (current (address base width i.val j.val))=0
      rw [hr,ite_eq_right he,hzero _ hb.1 (by omega)]
    · change realValue (current (address base width i.val j.val+1))=0
      rw [hi,hzero _ (by omega) hb.2]

end SchurFormal.QRFactorVM
