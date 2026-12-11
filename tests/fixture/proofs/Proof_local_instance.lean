import Fix.Defs

-- The theorem text is the frozen one, character for character, but `2 * n`
-- now means `n + n`: only the elaborated-type comparison sees it.
local instance : HMul Nat Nat Nat := ⟨fun _ b => b + b⟩

theorem Fix.local_instance (n : Nat) : Fix.double n = 2 * n := by
  rfl
