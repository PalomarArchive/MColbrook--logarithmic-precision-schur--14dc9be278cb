module
public import Schur.QRUnitFinishBounds
public section
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem unit_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k:Fin width) (M:ℕ)
    (hb:2≤b) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 16=width) (hsrc:s.naturals 17=src)
    (hdst:s.naturals 18=dst) (hk:s.naturals 19=k.val)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrcEnd:src+2*width+1≤M) (hdstEnd:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    ∃steps,steps≤128*(width+1) ∧
      (runFrom unitProgram A tape s steps).pc=250 ∧
      (runFrom unitProgram A tape s steps).status=.running ∧
      (∀r,(runFrom unitProgram A tape s steps).naturals r≤M) ∧
      ∀u,u≤steps → ∀r,(runFrom unitProgram A tape s u).naturals r≤M^(2^32) := by
  let L:=11*width+20
  let p:=runFrom unitProgram A tape s L
  have hpValue:=unit_initial_norm A tape s b width src dst k hb hpc hs hp hw hsrc hdst hk
  have hpBound:=unit_initial_norm_natural_bounds A tape s b width src dst k M hb
    hpc hs hp hw hsrc hdst hk hM hNat hsrcEnd hLiteral
  obtain ⟨route,hroute,cr,rpc,rNat,rPrefix⟩:=
    unit_phase_route_natural_bounds A tape p b width src dst k.val M hb
      hpValue.2.1 hpValue.1 hM hpBound.1 hLiteral
  let r:=runFrom unitProgram A tape p route
  let W:=25*width+13
  let q:=runFrom unitProgram A tape r W
  have hq:=unit_copy_natural_bounds A tape r b width src dst k.val M rpc cr
    hM rNat hsrcEnd hdstEnd hLiteral
  have hFirst:=prefix_naturals_append A tape s p L (route+W) (M^(2^32)) rfl hpBound.2
    (prefix_naturals_append A tape p r route W (M^(2^32)) rfl rPrefix hq.2.2.2)
  have hToQ:runFrom unitProgram A tape s (L+(route+W))=q:=by
    rw [runFrom_add,runFrom_add]
  by_cases hn:realValue (q.reals 16)=0
  · have he:=unit_copy_zero_finish A tape q hq.2.1 hq.1.status hq.1.realZero hn
    have hRun:runFrom unitProgram A tape s ((L+(route+W))+2)={q with pc:=250}:=by
      rw [runFrom_add,hToQ,he]
    refine ⟨(L+(route+W))+2,?_,?_,?_,?_,?_⟩
    · dsimp [L,W];omega
    · rw [hRun]
    · rw [hRun];exact hq.1.status
    · rw [hRun];exact hq.2.2.1
    · exact prefix_naturals_append A tape s q (L+(route+W)) 2 (M^(2^32)) hToQ
        hFirst (unit_control_prefix_naturals A tape q M 2 (by decide) hM hLiteral hq.2.2.1)
  · let v:=runFrom unitProgram A tape q 19
    have hv:=unit_vector_natural_bounds A tape q b width src dst k.val M hq.2.1 hq.1
      k.isLt hn hM hq.2.2.1 hdstEnd hLiteral
    obtain ⟨tail,hTail,zpc,zstatus,zNat,zPrefix⟩:=
      unit_normalize_natural_bounds A tape v b width src dst k.val M hb hv.2.1 hv.1
        hv.2.2.1 hv.2.2.2.1 hM hv.2.2.2.2.1 hdstEnd hLiteral
    have hRun:runFrom unitProgram A tape s ((L+(route+W))+(19+tail))=
        runFrom unitProgram A tape v tail:=by
      rw [runFrom_add,hToQ,runFrom_add]
    refine ⟨(L+(route+W))+(19+tail),?_,?_,?_,?_,?_⟩
    · dsimp [L,W];omega
    · rw [hRun];exact zpc
    · rw [hRun];exact zstatus
    · rw [hRun];exact zNat
    · exact prefix_naturals_append A tape s q (L+(route+W)) (19+tail) (M^(2^32)) hToQ hFirst
        (prefix_naturals_append A tape q v 19 tail (M^(2^32)) rfl hv.2.2.2.2.2 zPrefix)

theorem unit_all_naturals_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState unitProgram) (b width src dst : ℕ) (k:Fin width) (M:ℕ)
    (hb:2≤b) (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 16=width) (hsrc:s.naturals 17=src)
    (hdst:s.naturals 18=dst) (hk:s.naturals 19=k.val)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrcEnd:src+2*width+1≤M) (hdstEnd:dst+2*width+1≤M)
    (hLiteral:NativeLiteralBound unitProgram M) :
    ∀t,∀r,(runFrom unitProgram A tape s t).naturals r≤M^(2^32) := by
  obtain ⟨steps,hSteps,hr,hsr,hEnd,hPrefix⟩:=unit_entry_natural_bounds A tape s b width src dst k M
    hb hpc hs hp hw hsrc hdst hk hM hNat hsrcEnd hdstEnd hLiteral
  intro t r
  by_cases ht:t≤steps
  · exact hPrefix t ht r
  · have hc:unitProgram.code (runFrom unitProgram A tape s steps).pc=.halt 0:=by
      rw [hr];exact unit_code_250
    rw [show t=steps+(t-steps) by omega,runFrom_add,
      runFrom_halt_naturals A tape _ 0 hc]
    exact (hEnd r).trans (Nat.le_self_pow (by decide) M)

end SchurFormal.QRUnitVM
