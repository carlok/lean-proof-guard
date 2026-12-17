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

/-- An enumeration: on Lean 4.36+ it gets the generated `Colour.ctorIdx`, implemented by the
unsafe `Colour.ctorIdx._impl`. Neither is a violation. -/
inductive Colour
  | red | green | blue

/-- A forged constructor index: `Forged` lives in `Prop`, so Lean generates no `Forged.ctorIdx`,
and these two have the generated names but not the generated body. Both are violations. -/
inductive Forged : Prop
  | a | b

unsafe def Forged.ctorIdx._impl : Forged → Nat := fun _ => 7

@[implemented_by Forged.ctorIdx._impl] def Forged.ctorIdx : Forged → Nat := fun _ => 0

end EnvAuditNeg
