module
public import Schur.ExecutionComposition
public section
namespace SchurFormal.Operational
set_option autoImplicit false

theorem active_return_time_unique {P:Program} {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState P)
    (ret:Fin (P.extraLabels+1)) (base:Fin (P.extraNaturals+3))
    (hhalt:P.code ret=.halt base) (first second:ℕ)
    (hpcFirst:(runFrom P A tape s first).pc=ret)
    (hsFirst:(runFrom P A tape s first).status=.running)
    (hpcSecond:(runFrom P A tape s second).pc=ret)
    (hsSecond:(runFrom P A tape s second).status=.running) : first=second := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact runFrom_prefix_avoids_halt A tape s second hsSecond ret base hhalt first hlt hpcFirst
  · exact runFrom_prefix_avoids_halt A tape s first hsFirst ret base hhalt second hgt hpcSecond

#print axioms active_return_time_unique
end SchurFormal.Operational
