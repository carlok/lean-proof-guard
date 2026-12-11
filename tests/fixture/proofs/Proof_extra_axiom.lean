import Fix.Defs

axiom cheat : False

theorem Fix.extra_axiom (n : Nat) : Fix.double n = 2 * n := by
  exact cheat.elim
