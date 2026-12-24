/-! Definitions the frozen statements use. -/
namespace Fix

def double (n : Nat) : Nat := n + n

/-- An enumeration: Lean 4.36+ generates `Shape.ctorIdx` and its unsafe `Shape.ctorIdx._impl`,
which the audit must accept. -/
inductive Shape
  | point | line | plane
  deriving DecidableEq

end Fix
