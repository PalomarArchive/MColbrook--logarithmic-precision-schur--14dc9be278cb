module
public import Schur.InitialFormationSetup
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure FormationCallFrame (s t : MachineState formationProgram) : Prop where
  status : t.status=.running
  precision : t.precision=s.precision
  naturals : ∀r,128≤r.val → t.naturals r=s.naturals r
  reals : ∀r,32≤r.val → t.reals r=s.reals r

theorem formation_call_transfer {P : Program}
    (e : SubroutineEmbedding P formationProgram) (hN : P.extraNaturals+3≤64) (hR : P.realRegisters≤32)
    (hn : ∀i,(e.naturals i).val=i.val) (hr : ∀i,(e.reals i).val=i.val)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt base) (ha : ∀pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (steps : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      let u:=projectState e.toRegisterEmbedding 0 s
      let v:=runFrom P A tape u steps
      v.pc=ret ∧ v.status=.running ∧ v.precision=u.precision) :
    let src:=runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps
    let dst:=runFrom formationProgram A tape s steps
    FormationCallFrame s dst ∧ dst.pc=e.labels ret ∧ dst.memory=src.memory ∧ dst.usedBits=src.usedBits ∧
      (∀i,dst.reals (e.reals i)=src.reals i) ∧ (∀i,dst.naturals (e.naturals i)=src.naturals i) := by
  have hf:=kernel_subroutine_call e ret base hhalt ha A tape s steps hpc ⟨hfinish.1,hfinish.2.1⟩
  have nn (r : Fin 192) (h128 : 128≤r.val) : ∀i,e.naturals i≠r := by
    intro i hi
    have hv:=congrArg Fin.val hi
    rw [hn] at hv
    have hi:=i.isLt
    omega
  have rr (r : Fin 64) (h32 : 32≤r.val) : ∀i,e.reals i≠r := by
    intro i hi
    have hv:=congrArg Fin.val hi
    rw [hr] at hv
    have hi:=i.isLt
    omega
  exact ⟨⟨hf.2.1,hf.2.2.2.1.trans hfinish.2.2,
    fun r h128=>hf.2.2.2.2.2.2.2.2 r (nn r h128),
    fun r h32=>hf.2.2.2.2.2.2.2.1 r (rr r h32)⟩,
    hf.1,hf.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1,hf.2.2.2.2.2.2.1⟩

theorem formation_context_call (s t : MachineState formationProgram)
    (b n input sample scaled out width J ell entryCap used : ℕ) (gamma : ℝ)
    (h : FormationContext s b n input sample scaled out width J ell entryCap used gamma)
    (frame : FormationCallFrame s t) :
    FormationContext t b n input sample scaled out width J ell entryCap used gamma := by
  have hn (r : Fin 192) (hr : 128≤r.val) : t.naturals r=s.naturals r:=frame.naturals r hr
  have hv (r : Fin 64) (hr : 32≤r.val) : realValue (t.reals r)=realValue (s.reals r):=
    congrArg realValue (frame.reals r hr)
  exact ⟨frame.status,frame.precision.trans h.precision,
    (hn 128 (by decide)).trans h.order,(hn 129 (by decide)).trans h.inputBase,
    (hn 130 (by decide)).trans h.sampleBase,(hn 131 (by decide)).trans h.scaledBase,
    (hn 132 (by decide)).trans h.outputBase,(hn 133 (by decide)).trans h.sampleWidth,
    (hn 134 (by decide)).trans h.terms,(hn 135 (by decide)).trans h.cutoff,
    (hn 136 (by decide)).trans h.capacity,(hn 137 (by decide)).trans h.used,
    (hn 138 (by decide)).trans h.size,(hn 139 (by decide)).trans h.components,
    (hn 140 (by decide)).trans h.zero,(hn 141 (by decide)).trans h.one,
    (hn 142 (by decide)).trans h.two,(hn 143 (by decide)).trans h.flag,
    (hv 32 (by decide)).trans h.gamma,(hv 33 (by decide)).trans h.logTwo,(hv 34 (by decide)).trans h.pi⟩

end SchurFormal.InitialFormationVM
