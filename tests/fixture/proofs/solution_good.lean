import Fix.Defs

theorem solution (n : Nat) : Fix.double n = 2 * n := by
  unfold Fix.double
  omega
