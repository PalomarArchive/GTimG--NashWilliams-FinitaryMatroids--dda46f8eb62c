module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Closure

@[expose] public section

/-- A common independent set splits into two parts whose respective closures cover the
common ground set. The equality of the two ground sets is a hypothesis of P114. -/
def Matroid.SatisfiesIntersection {α : Type*} (M N : Matroid α) : Prop :=
  ∃ J₀ J₁ : Set α, Disjoint J₀ J₁ ∧ M.Indep (J₀ ∪ J₁) ∧ N.Indep (J₀ ∪ J₁) ∧
    M.closure J₀ ∪ N.closure J₁ = M.E
