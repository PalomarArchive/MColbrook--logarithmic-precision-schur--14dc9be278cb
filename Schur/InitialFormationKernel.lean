module
public import Schur.InitialFormationNumericValue
public section
namespace SchurFormal.InitialFormationVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem formation_entry_some {n cap : ℕ}
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState formationProgram) (b input sample scaled out width J ell nextBit : ℕ) (gamma : ℝ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hnative : s.naturals 128=n) (hi : s.naturals 129=input) (hg : s.naturals 130=sample)
    (ht : s.naturals 131=scaled) (ho : s.naturals 132=out) (hw : s.naturals 133=width)
    (hJ : s.naturals 134=J) (hell : s.naturals 135=ell) (hE : s.naturals 136=n^3)
    (hgamma : realValue (s.reals 32)=gamma)
    (h2 : realValue (s.reals 33)=samplerReducedLog b J 2)
    (hpi : realValue (s.reals 34)=samplerRoundedPi b J)
    (hvalue : samplerMatrixAt tape s.usedBits 0 (n^3) b J ell width n n=some (Ghat,nextBit,n*n))
    (hell1 : 1≤ell) (hem : ell≤width) (hb : 2≤b) (hwb : width≤b) (hJpos : 1≤J)
    (hcap : nextBit≤cap) (hscaledError : roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60)
    (hn : 1≤n) (hOrder : (n:ℝ)^2*roundingUnit b≤1/4)
    (hinput : input+2*n*n≤scaled) (hscaled : scaled+2*n*n≤sample)
    (hout : out≤scaled) (hleft : out ≤ input ∨ input+2*n*n≤out)
    (storage : StorageInvariant s) :
    ∃steps≤1024*(n+1)^2*(width+J+1),
      FormationValueReturn A Ghat (runFrom formationProgram A tape s steps)
        b input sample scaled out width J ell (n^3) nextBit gamma ∧
      StorageInvariant (runFrom formationProgram A tape s steps) := by
  let prep:=10*n*n+22
  let p:=runFrom formationProgram A tape s prep
  have rp:=formation_prepare_sampler A tape s b input sample scaled out width J ell (n^3) gamma
    hpc hs hp hnative hi hg ht ho hw hJ hell hE hgamma h2 hpi
  obtain ⟨sampling,hsampling,rq⟩:=formation_sample_value A Ghat tape s p b input sample scaled out width J ell (n^3) nextBit gamma rp hvalue
    hell1 hem hb hwb hJpos hcap hscaledError hn hOrder (by omega)
  let q:=runFrom formationProgram A tape p sampling
  obtain ⟨numeric,hnumeric,result⟩:=formation_numeric_value A Ghat tape s q b input sample scaled out width J ell (n^3) nextBit gamma rq
    hb hn hinput hscaled hout hleft
  have execution : runFrom formationProgram A tape s (prep+(sampling+numeric))=
      runFrom formationProgram A tape q numeric:=by rw [runFrom_add,runFrom_add]
  have bound : prep+(sampling+numeric)≤1024*(n+1)^2*(width+J+1):=by
    have total : prep+(sampling+numeric)≤512*(n*n)*(width+J+1)+70*n*n+76:=by
      dsimp [prep]
      nlinarith
    have hL : 1≤width+J+1:=by omega
    have extra:=Nat.mul_le_mul_left (70*n*n+76) hL
    simp only [Nat.mul_one] at extra
    have split : (582*n*n+76)*(width+J+1)=512*(n*n)*(width+J+1)+(70*n*n+76)*(width+J+1):=by ring
    have intermediate : prep+(sampling+numeric)≤(582*n*n+76)*(width+J+1):=by rw [split];omega
    have base : 582*n*n+76≤1024*(n+1)^2:=by nlinarith
    exact intermediate.trans (Nat.mul_le_mul_right (width+J+1) base)
  refine ⟨prep+(sampling+numeric),bound,?_,runFrom_storageInvariant _ A tape s storage _⟩
  rw [execution]
  exact result

theorem formation_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState formationProgram) (steps : ℕ)
    (hfinish : (runFrom formationProgram A tape s steps).status=.running) :
    ∀i<steps,(runFrom formationProgram A tape s i).pc≠900:=
  runFrom_prefix_avoids_halt A tape s steps hfinish 900 0 formation_code_900

end SchurFormal.InitialFormationVM
