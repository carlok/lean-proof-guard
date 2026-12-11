import Fix.Defs

/-! The library's own proof of the pinned statement (see Challenge.lean). -/

theorem Fix.good (n : Nat) : Fix.double n = 2 * n := by
  unfold Fix.double
  omega
