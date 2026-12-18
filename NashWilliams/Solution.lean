module

public import NashWilliams.Intersection
public import NashWilliams.Induction

@[expose] public section

/-- Nash-Williams intersection for two finitary matroids on a common ground. -/
theorem NW.intersection {α : Type*} (M N : Matroid α) [M.Finitary] [N.Finitary] (hE : M.E = N.E) :
    M.SatisfiesIntersection N := by
  exact NW.two_passes hE (NW.local_to_global NW.preserved_V)
    (NW.local_to_global NW.preserved_U)
