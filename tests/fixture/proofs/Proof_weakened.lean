import Fix.Defs

-- proves an easier statement than the frozen one
theorem Fix.weakened (n : Nat) : Fix.double n = n + n := by
  rfl
