module
public import Schur.QRSubroutineCall
public import Schur.NativeFinitePrefixBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem subroutine_source_literal_bound {P Q:Program} (e:SubroutineEmbedding P Q)
    (ret:Fin (P.extraLabels+1)) (base:Fin (P.extraNaturals+3))
    (hret:P.code ret=.halt base) (hactive:∀pc,pc≠ret → e.active pc)
    (M:ℕ) (hLiteral:NativeLiteralBound Q M):NativeLiteralBound P M:=by
  intro pc dst value next hc
  have hp:pc≠ret:=by
    intro hh
    rw [hh,hret] at hc
    cases hc
  apply hLiteral (e.labels pc) (e.naturals dst) value (e.labels next)
  rw [e.code pc (hactive pc hp),hc]
  rfl

end SchurFormal.Operational
