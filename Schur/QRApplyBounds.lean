module
public import Schur.QRApplyLeftBounds
public import Schur.QRApplyRightBounds
public import Schur.QRApplyCoefficientBounds
public import Schur.QRApplyAxpyBounds
public import Schur.QRApplyCopyBounds
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem apply_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState applyProgram) (b width w y work M : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hend : applyWorkspaceEnd width work+1≤M) :
    (∀ t,t≤104*width+78 → ∀ r,(runFrom applyProgram A tape s t).naturals r≤M^(2^32)) ∧
      ∀ r,(runFrom applyProgram A tape s (104*width+78)).naturals r≤M := by
  let p := runFrom applyProgram A tape s (16*width+26)
  have hp0 := apply_prepare_left A tape s b width w y work hb hpc hs hp hm hw hy hwork hlayout hstorage
  have bp := apply_left_natural_bounds A tape s b width w y work M hb hpc hs hp hm hw hy hwork
    hlayout hstorage hM hNat hend
  let q := runFrom applyProgram A tape p (15*width+9)
  have hq := apply_prepare_right A tape s p b width w y work hb hlayout hp0
  have bq := apply_right_natural_bounds A tape s p b width w y work M hb hlayout hp0 hM bp.2 hend
  let r := runFrom applyProgram A tape q (24*width+21)
  have hr := apply_prepare_axpy A tape s q b width w y work hb hq
  have br := apply_coefficient_natural_bounds A tape s q b width w y work M hb hlayout.positive hq hM bq.2 hend
  let t := runFrom applyProgram A tape r (25*width+15)
  have ht := apply_prepare_copy A tape s r b width w y work hlayout hr
  have bt := apply_axpy_natural_bounds A tape s r b width w y work M hlayout hr hM br.2 hend
  have bu := apply_copy_natural_bounds A tape s t b width w y work M hlayout ht hM bt.2 hend
  have btu := prefix_naturals_append A tape r t (25*width+15) (24*width+7) (M^(2^32)) rfl bt.1 bu.1
  have brtu := prefix_naturals_append A tape q r (24*width+21) ((25*width+15)+(24*width+7))
    (M^(2^32)) rfl br.1 btu
  have bqrtu := prefix_naturals_append A tape p q (15*width+9)
    ((24*width+21)+((25*width+15)+(24*width+7))) (M^(2^32)) rfl bq.1 brtu
  have ball := prefix_naturals_append A tape s p (16*width+26)
    ((15*width+9)+((24*width+21)+((25*width+15)+(24*width+7)))) (M^(2^32)) rfl bp.1 bqrtu
  constructor
  · intro k hk a
    exact ball k (by omega) a
  · have he : runFrom applyProgram A tape s (104*width+78)=
        runFrom applyProgram A tape t (24*width+7) := by
      rw [show 104*width+78=(16*width+26)+
        ((15*width+9)+((24*width+21)+((25*width+15)+(24*width+7)))) by omega,
        runFrom_add,runFrom_add,runFrom_add,runFrom_add]
    rw [he]
    exact bu.2

end SchurFormal.QRApplyVM
