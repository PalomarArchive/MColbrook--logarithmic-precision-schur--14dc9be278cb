module

public import Schur.QRUnitControl
public import Schur.QRDotReversal

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational SchurFormal.QRNormVM SchurFormal.QRAxpyVM SchurFormal.QRNormalizeVM
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def unitVector (width : ℕ) (memory : ℕ → BinaryFloat) (base : ℕ) :
    EuclideanSpace ℂ (Fin width) := normalizeBufferVector width memory base

theorem unit_norm_list (width : ℕ) (memory : ℕ → BinaryFloat) (base : ℕ) :
    (List.range width).map (normMemoryVector memory base)=List.ofFn (ofLp (unitVector width memory base)) := by
  rw [MultiplyVM.range_map_eq_ofFn]
  rfl

theorem unit_copy_vector (width : ℕ) (memory : ℕ → BinaryFloat) (base : ℕ) :
    axpyBufferVector width memory base 2=unitVector width memory base := rfl

theorem unit_context_pc (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) (pc : Fin 251) :
    UnitContext {s with pc:=pc} b width src dst k :=
  ⟨h.status,h.precision,h.width,h.src,h.dst,h.leading,h.zero,h.one,h.two,h.flag,h.realZero⟩

theorem unitNormMiddle_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitNormMiddle s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitNormMiddle]

theorem unitPhaseStart_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitPhaseStart s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitPhaseStart]

theorem unitPhaseFinish_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitPhaseFinish s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitPhaseFinish]

theorem unitCopyStart_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitCopyStart s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitCopyStart]

theorem unitLeadingStart_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitLeadingStart s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitLeadingStart]

theorem unitStoreLeading_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitStoreLeading s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitStoreLeading]

theorem unitNormalizeStart_context (s : MachineState unitProgram) (b width src dst k : ℕ)
    (h : UnitContext s b width src dst k) :
    UnitContext (unitNormalizeStart s) b width src dst k := by
  rcases h with ⟨hs,hp,hw,hsrc,hdst,hk,hz,h1,h2,hf,hrz⟩
  constructor <;> simp_all [unitNormalizeStart]

theorem unit_store_memory_frame (s : MachineState unitProgram) (a : ℕ)
    (ha0 : a≠s.naturals 18+2*s.naturals 19)
    (ha1 : a≠s.naturals 18+2*s.naturals 19+1) :
    (unitStoreLeading s).memory a=s.memory a := by
  simp [unitStoreLeading,ha0,ha1]

theorem unit_store_vector (s : MachineState unitProgram) (b width dst : ℕ)
    (k : Fin width) (x : EuclideanSpace ℂ (Fin width))
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k.val)
    (hx : unitVector width s.memory dst=x)
    (hv : (⟨realValue (s.reals 7),realValue (s.reals 8)⟩ : ℂ)=
      qrRoundedLeadingUpdate b (x k) (qrRoundedNorm b (List.ofFn (ofLp x)))) :
    unitVector width (unitStoreLeading s).memory dst=qrRoundedHouseholderVector b k x := by
  ext i
  by_cases hi : i=k
  · subst i
    simpa [unitVector,normalizeBufferVector,normalizeComplexAt,unitStoreLeading,
      hdst,hk,qrRoundedHouseholderVector] using hv
  · have hiv : i.val≠k.val := by
      intro he
      exact hi (Fin.ext he)
    have h00 : dst+2*i.val≠dst+2*k.val := by omega
    have h01 : dst+2*i.val≠dst+2*k.val+1 := by omega
    have h10 : dst+2*i.val+1≠dst+2*k.val := by omega
    have h11 : dst+2*i.val+1≠dst+2*k.val+1 := by omega
    have hh := congrArg (fun v : EuclideanSpace ℂ (Fin width) => v i) hx
    simpa [unitVector,normalizeBufferVector,normalizeComplexAt,unitStoreLeading,
      hdst,hk,qrRoundedHouseholderVector,hi,Ne.symm hi,hiv,
      h00,h01,h10,h11,Ne.symm h00,Ne.symm h01,Ne.symm h10,Ne.symm h11] using hh

end SchurFormal.QRUnitVM
