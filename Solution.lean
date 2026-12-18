module

public import NashWilliams.Solution

/-- Nash-Williams' matroid intersection conjecture on an arbitrary common ground set. -/
public theorem P114 {α : Type*} (M N : Matroid α) [M.Finitary] [N.Finitary] (hE : M.E = N.E) :
    M.SatisfiesIntersection N := by
  exact NW.intersection M N hE
