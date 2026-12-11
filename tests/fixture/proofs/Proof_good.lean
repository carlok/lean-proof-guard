import Fix.Defs

theorem Fix.good (n : Nat) : Fix.double n = 2 * n := by
  unfold Fix.double
  omega
