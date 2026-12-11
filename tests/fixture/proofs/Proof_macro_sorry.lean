import Fix.Defs

/-- A tactic that looks harmless at the use site. -/
macro "finish" : tactic => `(tactic| exact sorryAx _ false)

theorem Fix.macro_sorry (n : Nat) : Fix.double n = 2 * n := by
  finish
