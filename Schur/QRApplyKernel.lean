module

public import Schur.QRApplyFinish

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem apply_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (b width w y work : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s) :
    ApplyKernelReturn s (runFrom applyProgram A tape s (104*width+78)) b width w y work := by
  let p := runFrom applyProgram A tape s (16*width+26)
  have hp0 := apply_prepare_left A tape s b width w y work hb hpc hs hp hm hw hy hwork hlayout hstorage
  let q := runFrom applyProgram A tape p (15*width+9)
  have hq := apply_prepare_right A tape s p b width w y work hb hlayout hp0
  let r := runFrom applyProgram A tape q (24*width+21)
  have hr := apply_prepare_axpy A tape s q b width w y work hb hq
  let t := runFrom applyProgram A tape r (25*width+15)
  have ht := apply_prepare_copy A tape s r b width w y work hlayout hr
  let u := runFrom applyProgram A tape t (24*width+7)
  have hu := apply_copy_finish A tape s t b width w y work hlayout ht
  have he : runFrom applyProgram A tape s (104*width+78)=u := by
    rw [show 104*width+78=(16*width+26)+
      ((15*width+9)+((24*width+21)+((25*width+15)+(24*width+7)))) by omega,
      Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add]
  rw [he]
  exact hu

theorem apply_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (b width w y work : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s) :
    ∀ i<104*width+78,(runFrom applyProgram A tape s i).pc≠400 := by
  have he := apply_entry_return A tape s b width w y work hb hpc hs hp hm hw hy hwork hlayout hstorage
  exact runFrom_prefix_avoids_halt A tape s (104*width+78) he.context.status 400 0 apply_code_400

theorem apply_steps_bound (width : ℕ) : 104*width+78≤256*(width+1) := by omega

end SchurFormal.QRApplyVM
