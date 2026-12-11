import PathLib.Basic

/-! The pinned statement, with `sorry`: the solution must prove exactly this. -/

theorem PathDep.good (n : Nat) : PathLib.triple n = 3 * n := by
  sorry
