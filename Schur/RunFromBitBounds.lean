module
public import Schur.TapeLocality
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem runFrom_usedBits_monotone {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool) (s : MachineState P) :
    Monotone (fun steps=>(runFrom P A tape s steps).usedBits) := by
  apply monotone_nat_of_le_succ
  intro steps
  exact transition_usedBits_ge P A tape _

theorem runFrom_bits_eq_before_active_return {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool) (s : MachineState P)
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (code : P.code ret=.halt base) (finish : ℕ)
    (returnPC : (runFrom P A tape s finish).pc=ret)
    (returnBits : (runFrom P A tape s finish).usedBits=s.usedBits)
    (time : ℕ) (running : (runFrom P A tape s time).status=.running) :
    (runFrom P A tape s time).usedBits=s.usedBits := by
  have timeBound:time≤finish:=by
    by_contra larger
    have excludes:=runFrom_prefix_avoids_halt A tape s time running ret base code finish (by omega)
    exact excludes returnPC
  have monotoneBits:=runFrom_usedBits_monotone A tape s
  have lower:s.usedBits≤(runFrom P A tape s time).usedBits:=monotoneBits (Nat.zero_le time)
  have upper:(runFrom P A tape s time).usedBits≤s.usedBits:=
    (monotoneBits timeBound).trans_eq returnBits
  omega

#print axioms runFrom_usedBits_monotone
#print axioms runFrom_bits_eq_before_active_return
end SchurFormal.Operational
