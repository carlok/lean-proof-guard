/-
A module that `EnvAudit.lean` must reject, declaration by declaration.
`lean-proof-guard env-audit-selftest` compiles it on its own (it is not part of any Lake library) and checks
that the audit reports exactly the violations listed there. It imports nothing beyond `Init`.
-/
module

public section

namespace EnvAuditNeg

axiom userAxiom : 1 = 2

theorem usesSorry : 1 = 2 := sorry

theorem usesUserAxiom : 1 = 2 := userAxiom

theorem usesNativeDecide : 10 < 11 := by native_decide

unsafe def unsafeDef : Nat := 0

partial def partialDef (n : Nat) : Nat := partialDef n

@[implemented_by unsafeDef] def implementedByDef : Nat := 0

@[extern "env_audit_neg_extern"] opaque externDef : Nat → Nat

/-- A structurally recursive definition: the compiler's `structRec._unsafe_rec` is not a
violation, and neither is this. -/
def structRec : Nat → Nat
  | 0 => 0
  | n + 1 => structRec n

theorem clean : structRec 0 + 1 = structRec 0 + 1 := rfl

end EnvAuditNeg
