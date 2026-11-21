module

public import Schur.QRUnitVector

public section
namespace SchurFormal.QRUnitVM
open SchurFormal.Operational
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance unitPreparedLinked_reals :
    NeZero (linkedProgram unitShape unitConstants unitFallback unitBlocks).realRegisters :=
  ⟨by change (32 : ℕ)≠0;decide⟩

structure UnitCopiedState (s t : MachineState unitProgram) (b width src dst : ℕ)
    (k : Fin width) : Prop where
  context : UnitContext t b width src dst k.val
  cached : UnitCachedInput t b width (unitVector width s.memory src) k
  pc : t.pc=120
  vector : unitVector width t.memory dst=unitVector width s.memory src
  usedBits : t.usedBits=s.usedBits
  memory : ∀ a,(∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) → t.memory a=s.memory a

theorem unit_prepare_copy {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k : Fin width) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 16=width) (hsrc : s.naturals 17=src)
    (hdst : s.naturals 18=dst) (hk : s.naturals 19=k.val)
    (hd : QRReverseVM.ReverseBuffersDisjoint width src 2 dst 2)
    (hfit : ∀ j<width,fitsPrecision b (s.memory (src+2*j)) ∧
      fitsPrecision b (s.memory (src+2*j+1))) :
    ∃ steps≤36*width+48,
      UnitCopiedState s (runFrom unitProgram A tape s steps) b width src dst k := by
  let p := runFrom unitProgram A tape s (11*width+20)
  have hp0 := unit_initial_norm A tape s b width src dst k hb hpc hs hp hw hsrc hdst hk
  have cp : UnitContext p b width src dst k.val := hp0.1
  have pp : p.pc=43 := hp0.2.1
  have pm : p.memory=s.memory := hp0.2.2.1
  have pb : p.usedBits=s.usedBits := hp0.2.2.2.1
  have pn : realValue (p.reals 16)=qrRoundedNorm b
      (List.ofFn (ofLp (unitVector width s.memory src))) := hp0.2.2.2.2.1
  have pz : (⟨realValue (p.reals 17),realValue (p.reals 18)⟩ : ℂ)=
      unitVector width s.memory src k := hp0.2.2.2.2.2
  obtain ⟨route,hrb,hr⟩ := unit_phase_route A tape p b width src dst k.val hb pp cp
  let q := runFrom unitProgram A tape p route
  have cq : UnitContext q b width src dst k.val := hr.1
  have qp : q.pc=70 := hr.2.1
  have qm : q.memory=s.memory := hr.2.2.1.trans pm
  have qb : q.usedBits=s.usedBits := hr.2.2.2.1.trans pb
  have qcache : UnitCachedInput q b width (unitVector width s.memory src) k := by
    constructor
    · have h16 : q.reals 16=p.reals 16 := hr.2.2.2.2.1 16 (by decide) (by decide)
      exact (congrArg realValue h16).trans pn
    · have h17 : q.reals 17=p.reals 17 := hr.2.2.2.2.1 17 (by decide) (by decide)
      have h18 : q.reals 18=p.reals 18 := hr.2.2.2.2.1 18 (by decide) (by decide)
      rw [h17,h18]
      exact pz
    · intro hn
      have hpn : realValue (p.reals 16)≠0 := by rw [pn];exact hn
      have hph : (⟨realValue (q.reals 19),realValue (q.reals 20)⟩ : ℂ)=
          qrRoundedPhase b (⟨realValue (p.reals 17),realValue (p.reals 18)⟩ : ℂ) :=
        hr.2.2.2.2.2 hpn
      rw [pz] at hph
      exact hph
  have qx : unitVector width q.memory src=unitVector width s.memory src := by rw [qm]
  have qfit : ∀ j<width,fitsPrecision b (q.memory (src+2*j)) ∧
      fitsPrecision b (q.memory (src+2*j+1)) := by
    intro j hj
    rw [qm]
    exact hfit j hj
  let r := runFrom unitProgram A tape q (25*width+13)
  have hr0 := unit_copy_stage A tape q b width src dst k (unitVector width s.memory src)
    hb qp cq qcache qx hd qfit
  have cr : UnitContext r b width src dst k.val := hr0.1
  have rcache : UnitCachedInput r b width (unitVector width s.memory src) k := hr0.2.1
  have rp : r.pc=120 := hr0.2.2.1
  have rv : unitVector width r.memory dst=unitVector width s.memory src := hr0.2.2.2.1
  have rb : r.usedBits=s.usedBits := hr0.2.2.2.2.1.trans qb
  have rm (a : ℕ) (ha : ∀ j<width,a≠dst+2*j ∧ a≠dst+2*j+1) :
      r.memory a=s.memory a := (hr0.2.2.2.2.2 a ha).trans (congrFun qm a)
  have he : runFrom unitProgram A tape s ((11*width+20)+(route+(25*width+13)))=r := by
    rw [runFrom_add,runFrom_add]
  have hret : UnitCopiedState s
      (runFrom unitProgram A tape s ((11*width+20)+(route+(25*width+13))))
      b width src dst k := by
    rw [he]
    exact ⟨cr,rcache,rp,rv,rb,rm⟩
  exact ⟨(11*width+20)+(route+(25*width+13)),by omega,hret⟩

end SchurFormal.QRUnitVM
