import PathLib

theorem PathDep.good (n : Nat) : PathLib.triple n = 3 * n :=
  PathLib.triple_eq n
