module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Closure

/-!
# Nash-Williams' intersection conjecture for finitary matroids

Let M and N be matroids on the same set E. Suppose that each circuit of
each matroid is finite. Then there is a set I independent in both matroids
and a partition of I into two parts such that each element of E is spanned
by the first part in M or by the second part in N.

The ground set can be uncountable. Finitary is not a bound on the rank or
the cardinality of E. The theorem does not assert the result for all tame
matroids. The formulation follows LPBench P114.
-/

@[expose] public section

/-- A common independent set splits into two parts whose respective closures cover the
common ground set. The equality of the two ground sets is a hypothesis of P114. -/
def Matroid.SatisfiesIntersection {α : Type*} (M N : Matroid α) : Prop :=
  ∃ J₀ J₁ : Set α, Disjoint J₀ J₁ ∧ M.Indep (J₀ ∪ J₁) ∧ N.Indep (J₀ ∪ J₁) ∧
    M.closure J₀ ∪ N.closure J₁ = M.E

/-- Nash-Williams' matroid intersection conjecture on an arbitrary common ground set. -/
theorem P114 {α : Type*} (M N : Matroid α) [M.Finitary] [N.Finitary] (hE : M.E = N.E) :
    M.SatisfiesIntersection N := by
  sorry
