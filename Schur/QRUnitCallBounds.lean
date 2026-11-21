module
public import Schur.QRUnitSetupBounds
public section
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler QRAxpyVM QRLeadingVM QRNormalizeVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance unitBoundLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32:ℕ)≠0;decide⟩

theorem unit_raw_copy_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ)
    (hpc:s.pc=80) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (h4:s.naturals 4=src) (h5:s.naturals 5=2)
    (h6:s.naturals 6=src) (h7:s.naturals 7=2)
    (h8:s.naturals 8=dst) (h9:s.naturals 9=2) :
    let t:=runFrom unitProgram A tape s (25*width+4)
    UnitCallFrame unitFallback s t ∧ t.pc=120 := by
  let e:=unitCopyEmbedding unitFallback
  let u:=projectState e.toRegisterEmbedding 0 s
  have he:=axpy_entry_return A tape u b width src 2 src 2 dst 2
    rfl hs hp hw h4 h5 h6 h7 h8 h9
  have hf:=unit_call_transfer unitFallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    40 0 rfl (fun _ h=>h) A tape s (25*width+4) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
  exact ⟨hf.1,hf.2.1⟩

theorem unit_raw_leading_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b : ℕ)
    (hpc:s.pc=140) (hs:s.status=.running) (hp:s.precision=some b) :
    let t:=runFrom unitProgram A tape s 4
    UnitCallFrame unitFallback s t ∧ t.pc=144 := by
  let e:=unitLeadingEmbedding unitFallback
  let u:=projectState e.toRegisterEmbedding 0 s
  have he:=leading_entry_steps A tape u b rfl hs hp
  have hr:
      let t:=runFrom leadingProgram A tape u 4
      t.pc=4 ∧ t.status=.running ∧ t.precision=u.precision ∧ t.usedBits=u.usedBits := by
    rw [he]
    exact ⟨rfl,hs,rfl,rfl⟩
  have hf:=unit_call_transfer unitFallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    4 0 rfl (fun _ h=>h) A tape s 4 hpc hr
  exact ⟨hf.1,hf.2.1⟩

theorem unit_raw_normalize_call {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width base : ℕ)
    (hpc:s.pc=190) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (h4:s.naturals 4=base) (h5:s.naturals 5=base) :
    ∃steps,steps≤14*width+7 ∧
      UnitCallFrame unitFallback s (runFrom unitProgram A tape s steps) ∧
      (runFrom unitProgram A tape s steps).pc=213 ∧
      (runFrom normalizeProgram A tape
        (projectState (unitNormalizeEmbedding unitFallback).toRegisterEmbedding 0 s) steps).pc=23 ∧
      (runFrom normalizeProgram A tape
        (projectState (unitNormalizeEmbedding unitFallback).toRegisterEmbedding 0 s) steps).status=.running := by
  let e:=unitNormalizeEmbedding unitFallback
  let u:=projectState e.toRegisterEmbedding 0 s
  by_cases hd:realValue (s.reals 2)=0
  · have he:=normalize_entry_reject_return A tape u b rfl hs hp hd
    have hf:=unit_call_transfer unitFallback e (by decide) (by decide)
      (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
      23 0 rfl (fun _ h=>h) A tape s 7 hpc
      ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
    exact ⟨7,by omega,hf.1,hf.2.1,he.1,he.2.1⟩
  · have he:=normalize_entry_success_return A tape u b width base base rfl hs hp hw h4 h5 hd
    have hf:=unit_call_transfer unitFallback e (by decide) (by decide)
      (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
      23 0 rfl (fun _ h=>h) A tape s (14*width+7) hpc
      ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
    exact ⟨14*width+7,le_rfl,hf.1,hf.2.1,he.1,he.2.1⟩

end SchurFormal.QRUnitVM
