module
public import Schur.QRFactorCalls

public section
namespace SchurFormal.QRFactorVM
open SchurFormal.Operational SchurFormal.QRApplyVM SchurFormal.QRUnitVM
open SchurFormal.QRAxpyVM SchurFormal.QRTriMaskVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem factor_apply_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width w y work : ℕ) (hb : 2≤b)
    (hpc : s.pc=650) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s) :
    let q := runFrom factorProgram A tape s (104*width+78)
    FactorCallFrame s q ∧ q.pc=1050 ∧
      axpyBufferVector width q.memory y (2*width)=
        qrRoundedReflectorApply b (axpyBufferVector width s.memory w 2)
          (axpyBufferVector width s.memory y (2*width)) ∧
      ApplyMemoryFrame width y work s.memory q.memory := by
  let e := factorApplyEmbedding factorFallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := apply_entry_return A tape u b width w y work hb
    rfl hs hp hm hw hy hwork hlayout
    (projectState_storageInvariant e.toRegisterEmbedding 0 s hstorage)
  have hf := factor_call_transfer e (by decide)
    (by intro i;change 0+i.val=i.val;omega) 400 0 rfl (fun _ h => h)
    A tape s (104*width+78) hpc
    ⟨he.pc,he.context.status,he.context.precision.trans hp.symm,he.bits⟩
  exact ⟨hf.1,hf.2.1,by rw [hf.2.2.1];exact he.vector,
    by rw [hf.2.2.1];exact he.memory⟩

theorem factor_unit_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width src dst : ℕ) (k : Fin width) (hb : 2≤b)
    (hpc : s.pc=320) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 16=width) (hsrc : s.naturals 17=src)
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k.val)
    (hd : QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hstorage : StorageInvariant s) (hsmall : (width : ℝ)*roundingUnit b≤1/128) :
    ∃ steps≤128*(width+1),
      let q := runFrom factorProgram A tape s steps
      FactorCallFrame s q ∧ q.pc=570 ∧ q.naturals 23=0 ∧
        unitVector width q.memory dst=
          qrRoundedHouseholderUnit b k (unitVector width s.memory src) ∧
        ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → q.memory a=s.memory a := by
  let e := factorUnitEmbedding factorFallback
  let u := projectState e.toRegisterEmbedding 0 s
  have hfit := runFrom_storageFits factorProgram A tape s hstorage 0 b hp
  obtain ⟨steps,hbnd,he⟩ := unit_entry_return A tape u b width src dst k hb
    rfl hs hp hm hsrc hdst hk hd (fun j _ => ⟨hfit.2.2 _,hfit.2.2 _⟩)
  let v := runFrom unitProgram A tape u steps
  have hv : unitResult width dst v=
      some (qrRoundedHouseholderUnit b k (unitVector width s.memory src)) :=
    he.value.trans (unitCheckedValue_of_small b hb k _ hsmall)
  have flag : v.naturals 23=0 := by
    by_contra h
    simp [unitResult,h] at hv
  have value : unitVector width v.memory dst=
      qrRoundedHouseholderUnit b k (unitVector width s.memory src) := by
    simpa only [unitResult,flag,ite_true,Option.some.injEq] using hv
  have hf := factor_call_transfer e (by decide)
    (by intro i;change 0+i.val=i.val;omega) 250 0 rfl (fun _ h => h)
    A tape s steps hpc ⟨he.pc,he.status,he.precision.trans hp.symm,he.usedBits⟩
  exact ⟨steps,hbnd,hf.1,hf.2.1,(hf.2.2.2.2 23).trans flag,
    by rw [hf.2.2.1];exact value,
    fun a ha => by rw [hf.2.2.1];exact he.memory a ha⟩

theorem factor_mask_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState factorProgram) (b width base marker t : ℕ)
    (hb : 2≤b) (ht : t≤width) (hsep : base+2*width*width≤marker)
    (hpc : s.pc=1200) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hbase : s.naturals 17=base)
    (hmarker : s.naturals 18=marker) (hprefix : s.naturals 19=t) :
    let q := runFrom factorProgram A tape s (10*width^2+12*width+4*t+38)
    FactorCallFrame s q ∧ q.pc=1350 ∧
      (∀ i j : Fin width,
        SchurFormal.MultiplyVM.memoryComplex q.memory base width i.val j.val=
        qrLowerMask t (fun u v : Fin width =>
          SchurFormal.MultiplyVM.memoryComplex s.memory base width u.val v.val) i j) ∧
      ∀ a,TriMaskOutside width base marker a → q.memory a=s.memory a := by
  let e := factorMaskEmbedding factorFallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := triMask_entry_return A tape u b width base marker t hb ht hsep
    rfl hs hp hw hbase hmarker hprefix
  have hf := factor_call_transfer e (by decide)
    (by intro i;change 0+i.val=i.val;omega) 150 0 rfl (fun _ h => h)
    A tape s _ hpc ⟨he.pc,he.context.status,he.context.precision.trans hp.symm,he.bits⟩
  exact ⟨hf.1,hf.2.1,by rw [hf.2.2.1];exact he.matrix,
    by rw [hf.2.2.1];exact he.memory⟩

end SchurFormal.QRFactorVM
