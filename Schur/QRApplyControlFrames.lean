module

public import Schur.QRApplyControl
public import Schur.QRApplyFrames

public section
namespace SchurFormal.QRApplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem applyInitialize_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyInitialize s) := h

theorem applyYStart_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) :
    ApplyContext (applyYStart s) b width w y work := by
  rcases h with ⟨hs,hp,hm,hw,hy,hwork,hr,ho,he,hz,h1,h2,hstride,hsquare⟩
  constructor <;> simp_all [applyYStart]

theorem applyYStart_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyYStart s) := h

theorem applyDotStart_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) :
    ApplyContext (applyDotStart s) b width w y work := by
  rcases h with ⟨hs,hp,hm,hw,hy,hwork,hr,ho,he,hz,h1,h2,hstride,hsquare⟩
  constructor <;> simp_all [applyDotStart]

theorem applyDotStart_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyDotStart s) := h

theorem applyCoefficientStart_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) :
    ApplyContext (applyCoefficientStart s) b width w y work := by
  rcases h with ⟨hs,hp,hm,hw,hy,hwork,hr,ho,he,hz,h1,h2,hstride,hsquare⟩
  constructor <;> simp_all [applyCoefficientStart]

theorem applyCoefficientStart_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyCoefficientStart s) := h

theorem applyAxpyStart_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) :
    ApplyContext (applyAxpyStart s) b width w y work := by
  rcases h with ⟨hs,hp,hm,hw,hy,hwork,hr,ho,he,hz,h1,h2,hstride,hsquare⟩
  constructor <;> simp_all [applyAxpyStart]

theorem applyAxpyStart_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyAxpyStart s) := h

theorem applyCopyStart_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) :
    ApplyContext (applyCopyStart s) b width w y work := by
  rcases h with ⟨hs,hp,hm,hw,hy,hwork,hr,ho,he,hz,h1,h2,hstride,hsquare⟩
  constructor <;> simp_all [applyCopyStart]

theorem applyCopyStart_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyCopyStart s) := h

theorem applyFinish_context (s : MachineState applyProgram) (b width w y work : ℕ)
    (h : ApplyContext s b width w y work) :
    ApplyContext (applyFinish s) b width w y work := by
  rcases h with ⟨hs,hp,hm,hw,hy,hwork,hr,ho,he,hz,h1,h2,hstride,hsquare⟩
  constructor <;> simp_all [applyFinish]

theorem applyFinish_storage (s : MachineState applyProgram) (h : StorageInvariant s) :
    StorageInvariant (applyFinish s) := h

end SchurFormal.QRApplyVM
