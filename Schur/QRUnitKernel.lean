module

public import Schur.QRUnitFinish
public import Schur.QRUnitPrepare

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def unitCheckedValue (b : ℕ) {width : ℕ} (k : Fin width)
    (x : EuclideanSpace ℂ (Fin width)) : Option (EuclideanSpace ℂ (Fin width)) :=
  if qrRoundedNorm b (List.ofFn (ofLp x))=0 then some 0
  else if qrRoundedNorm b (List.ofFn (ofLp (qrRoundedHouseholderVector b k x)))=0 then none
  else some (qrRoundedNormalize b (qrRoundedHouseholderVector b k x))

structure UnitKernelReturn (s t : MachineState unitProgram) (b width dst : ℕ)
    (value : Option (EuclideanSpace ℂ (Fin width))) : Prop where
  pc : t.pc=250
  status : t.status=.running
  precision : t.precision=some b
  usedBits : t.usedBits=s.usedBits
  value : unitResult width dst t=value
  memory : ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a

theorem unit_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k : Fin width) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hsrc : s.naturals 17=src)
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k.val)
    (hd : QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hfit : ∀ j<width,fitsPrecision b (s.memory (src+2*j)) ∧
      fitsPrecision b (s.memory (src+2*j+1))) :
    ∃ steps≤128*(width+1),
      UnitKernelReturn s (runFrom unitProgram A tape s steps) b width dst
        (unitCheckedValue b k (unitVector width s.memory src)) := by
  obtain ⟨copied,hcb,hc⟩ := unit_prepare_copy A tape s b width src dst k hb
    hpc hs hp hw hsrc hdst hk hd hfit
  let q := runFrom unitProgram A tape s copied
  let x := unitVector width s.memory src
  have cq : UnitContext q b width src dst k.val := hc.context
  have qcache : UnitCachedInput q b width x k := hc.cached
  have qpc : q.pc=120 := hc.pc
  have qvec : unitVector width q.memory dst=x := hc.vector
  have qbits : q.usedBits=s.usedBits := hc.usedBits
  by_cases hn : qrRoundedNorm b (List.ofFn (ofLp x))=0
  · have qnorm : realValue (q.reals 16)=0 := qcache.norm.trans hn
    have hxzero : x=0 := (qrRoundedNorm_ofFn_zero_iff b hb x).mp hn
    have he : runFrom unitProgram A tape s (copied+2)={q with pc:=250} := by
      rw [runFrom_add]
      exact unit_copy_zero_finish A tape q qpc cq.status cq.realZero qnorm
    have hval : unitResult width dst {q with pc:=250}=unitCheckedValue b k x := by
      change (if q.naturals 23=0 then some (unitVector width q.memory dst) else none)=_
      rw [cq.flag]
      simp only [ite_true,unitCheckedValue,hn,ite_true]
      rw [qvec,hxzero]
    have hret : UnitKernelReturn s (runFrom unitProgram A tape s (copied+2)) b width dst
        (unitCheckedValue b k x) := by
      rw [he]
      exact ⟨rfl,cq.status,cq.precision,qbits,hval,hc.memory⟩
    exact ⟨copied+2,by omega,hret⟩
  · let r := runFrom unitProgram A tape q 19
    have hr := unit_vector_stage A tape q b width src dst k x qpc cq qcache qvec hn
    have cr : UnitContext r b width src dst k.val := hr.1
    have rpc : r.pc=160 := hr.2.2.1
    have rv : unitVector width r.memory dst=qrRoundedHouseholderVector b k x := hr.2.2.2.1
    have r3 : r.naturals 3=width := hr.2.2.2.2.1
    have r4 : r.naturals 4=dst := hr.2.2.2.2.2.1
    have rbits : r.usedBits=q.usedBits := hr.2.2.2.2.2.2.1
    obtain ⟨tail,htb,ht⟩ := unit_normalize_stage A tape r b width src dst k.val
      (qrRoundedHouseholderVector b k x) hb rpc cr r3 r4 rv
    let t := runFrom unitProgram A tape r tail
    have tpc : t.pc=250 := ht.1
    have ts : t.status=.running := ht.2.1
    have tp : t.precision=some b := ht.2.2.1
    have tb : t.usedBits=s.usedBits := ht.2.2.2.1.trans (rbits.trans qbits)
    have tv : unitResult width dst t=unitCheckedValue b k x := by
      rw [unitCheckedValue,ite_eq_right hn]
      exact ht.2.2.2.2.1
    have tm (a : ℕ) (ha : ∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) :
        t.memory a=s.memory a :=
      (ht.2.2.2.2.2 a ha).trans ((hr.2.2.2.2.2.2.2 a ha).trans (hc.memory a ha))
    have he : runFrom unitProgram A tape s (copied+(19+tail))=t := by
      rw [runFrom_add,runFrom_add]
    have hret : UnitKernelReturn s (runFrom unitProgram A tape s (copied+(19+tail))) b width dst
        (unitCheckedValue b k x) := by
      rw [he]
      exact ⟨tpc,ts,tp,tb,tv,tm⟩
    exact ⟨copied+(19+tail),by omega,hret⟩

theorem unit_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k : Fin width) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hsrc : s.naturals 17=src)
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k.val)
    (hd : QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hfit : ∀ j<width,fitsPrecision b (s.memory (src+2*j)) ∧
      fitsPrecision b (s.memory (src+2*j+1))) :
    ∃ steps≤128*(width+1),
      UnitKernelReturn s (runFrom unitProgram A tape s steps) b width dst
        (unitCheckedValue b k (unitVector width s.memory src)) ∧
      ∀ i<steps,(runFrom unitProgram A tape s i).pc≠250 := by
  obtain ⟨steps,hbnd,hr⟩ := unit_entry_return A tape s b width src dst k hb
    hpc hs hp hw hsrc hdst hk hd hfit
  exact ⟨steps,hbnd,hr,runFrom_prefix_avoids_halt A tape s steps hr.status 250 0 unit_code_250⟩

theorem unitCheckedValue_of_safe (b : ℕ) {width : ℕ} (k : Fin width)
    (x : EuclideanSpace ℂ (Fin width))
    (h : qrRoundedNorm b (List.ofFn (ofLp x))=0 ∨
      qrRoundedNorm b (List.ofFn (ofLp (qrRoundedHouseholderVector b k x)))≠0) :
    unitCheckedValue b k x=some (qrRoundedHouseholderUnit b k x) := by
  by_cases hz : qrRoundedNorm b (List.ofFn (ofLp x))=0
  · simp [unitCheckedValue,qrRoundedHouseholderUnit,hz]
  · have hv : qrRoundedNorm b (List.ofFn (ofLp (qrRoundedHouseholderVector b k x)))≠0 := h.resolve_left hz
    simp [unitCheckedValue,qrRoundedHouseholderUnit,hz,hv]

theorem unitCheckedValue_of_small (b : ℕ) (hb : 2≤b) {width : ℕ} (k : Fin width)
    (x : EuclideanSpace ℂ (Fin width)) (hsmall : (width : ℝ)*roundingUnit b≤1/128) :
    unitCheckedValue b k x=some (qrRoundedHouseholderUnit b k x) := by
  apply unitCheckedValue_of_safe
  by_cases hx : x=0
  · left
    exact (qrRoundedNorm_ofFn_zero_iff b hb x).mpr hx
  · right
    exact (qrRoundedNorm_ofFn_zero_iff b hb (qrRoundedHouseholderVector b k x)).not.mpr
      (qrRoundedHouseholderVector_ne_zero b hb k x hx hsmall)

end SchurFormal.QRUnitVM
