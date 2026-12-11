namespace PathLib

def triple (n : Nat) : Nat := n + n + n

theorem triple_eq (n : Nat) : triple n = 3 * n := by
  unfold triple
  omega

end PathLib
