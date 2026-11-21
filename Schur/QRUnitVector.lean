module

public import Schur.QRUnitCopy

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitVectorLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

theorem unit_vector_stage {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ)
    (k : Fin width) (x : EuclideanSpace ℂ (Fin width))
    (hpc : s.pc=120) (hc : UnitContext s b width src dst k.val)
    (hcache : UnitCachedInput s b width x k)
    (hx : unitVector width s.memory dst=x)
    (hn : qrRoundedNorm b (List.ofFn (ofLp x))≠0) :
    let t := runFrom unitProgram A tape s 19
    UnitContext t b width src dst k.val ∧ UnitCachedInput t b width x k ∧
      t.pc=160 ∧ unitVector width t.memory dst=qrRoundedHouseholderVector b k x ∧
      t.naturals 3=width ∧ t.naturals 4=dst ∧ t.usedBits=s.usedBits ∧
      ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a := by
  have hnorm : realValue (s.reals 16)≠0 := by rw [hcache.norm];exact hn
  let a : MachineState unitProgram := {s with pc:=122}
  have ca := unit_context_pc s b width src dst k.val hc 122
  have hca := unit_cached_pc s b width x k hcache 122
  let p := unitLeadingStart a
  have cp := unitLeadingStart_context a b width src dst k.val ca
  have hcp := unit_cached_leadingStart a b width x k hca
  have pz : (⟨realValue (p.reals 0),realValue (p.reals 1)⟩ : ℂ)=x k := by
    simpa [p,unitLeadingStart,a] using hcache.leading
  have pp : (⟨realValue (p.reals 2),realValue (p.reals 3)⟩ : ℂ)=qrRoundedPhase b (x k) := by
    simpa [p,unitLeadingStart,a] using hcache.phase hn
  have pr : realValue (p.reals 4)=qrRoundedNorm b (List.ofFn (ofLp x)) := by
    simpa [p,unitLeadingStart,a] using hcache.norm
  have hphase : (⟨realValue (p.reals 2),realValue (p.reals 3)⟩ : ℂ)=
      qrRoundedPhase b (⟨realValue (p.reals 0),realValue (p.reals 1)⟩ : ℂ) :=
    pp.trans (congrArg (qrRoundedPhase b) pz).symm
  let q := runFrom unitProgram A tape p 4
  have hq := unit_leading_call unitFallback A tape p b rfl cp.status cp.precision hphase
  have cq := unit_context_call p q b width src dst k.val cp hq.1
  have hcq := unit_cached_call p q b width x k hcp hq.1
  have qm : q.memory=s.memory := hq.2.2.1
  have qv : (⟨realValue (q.reals 7),realValue (q.reals 8)⟩ : ℂ)=
      qrRoundedLeadingUpdate b (x k) (qrRoundedNorm b (List.ofFn (ofLp x))) := by
    have hv : (⟨realValue (q.reals 7),realValue (q.reals 8)⟩ : ℂ)=
        qrRoundedLeadingUpdate b (⟨realValue (p.reals 0),realValue (p.reals 1)⟩ : ℂ)
          (realValue (p.reals 4)) := hq.2.2.2
    rw [pz,pr] at hv
    exact hv
  have qx : unitVector width q.memory dst=x := by rw [qm];exact hx
  have hv := unit_store_vector q b width dst k x cq.dst cq.leading qx qv
  have hmem (addr : ℕ) (ha : ∀ j<width,addr≠dst+2*j ∧ addr≠dst+2*j+1) :
      (unitStoreLeading q).memory addr=s.memory addr := by
    have hk0 : addr≠q.naturals 18+2*q.naturals 19 := by
      rw [cq.dst,cq.leading]
      exact (ha k.val k.isLt).1
    have hk1 : addr≠q.naturals 18+2*q.naturals 19+1 := by
      rw [cq.dst,cq.leading]
      exact (ha k.val k.isLt).2
    rw [unit_store_memory_frame q addr hk0 hk1,qm]
  have hexec : runFrom unitProgram A tape s 19=unitStoreLeading q := by
    rw [show 19=2+(5+(4+8)) by decide,runFrom_add,
      unit_copy_nonzero_finish A tape s hpc hc.status hc.realZero hnorm,
      runFrom_add,unit_leading_start_steps A tape a rfl ca.status,runFrom_add]
    exact unit_store_leading_steps A tape q hq.2.1 cq.status cq.zero cq.one cq.two
  rw [hexec]
  exact ⟨unitStoreLeading_context q b width src dst k.val cq,
    ⟨hcq.norm,hcq.leading,hcq.phase⟩,rfl,hv,
    by simp [unitStoreLeading,cq.width],by simp [unitStoreLeading,cq.dst],hq.1.usedBits,hmem⟩

end SchurFormal.QRUnitVM
