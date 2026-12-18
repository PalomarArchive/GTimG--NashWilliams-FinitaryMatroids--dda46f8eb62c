# Nash-Williams’ intersection conjecture for finitary matroids

**Tim Gehrunger** · Lean 4.37.0 · [Apache-2.0](LICENSE)

We prove Nash-Williams’ matroid intersection conjecture, stating that any two finitary matroids on a common ground set admit a common independent set that can be partitioned into two parts whose respective closures cover the ground set. The countable case was previously established by Attila Joó in 2021.

Johannes Carmesin introduced me to this problem, which he also discusses in a [blog post](https://matroidunion.org/?p=6408). It is LPBench problem P114, “Nash-Williams’ matroid intersection conjecture”, whose statement had already been formalized in Lean by the LPBench team.

On the night of 17–18 December 2026, I obtained the proof by running an updated version of ProofCouncil with GPT-6.3 Astra as the Author. The proof was subsequently formalized in Lean using Codex, again with GPT-6.3 Astra.

We are currently working on an article explaining the proof.

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Proof map](#proof-map) · [Formalization metadata](formalization.yaml)

## What is proved

Let $M$ and $N$ be finitary matroids on the same ground set $E$. There are
disjoint sets $J_0,J_1$ such that $J_0\cup J_1$ is independent in both matroids and

$$
\operatorname{cl}_M(J_0)\cup\operatorname{cl}_N(J_1)=E.
$$

Here *finitary* means that every circuit is finite. The theorem allows
arbitrary ground sets, **including uncountable ones**. It does not assume
finite rank, representability, or a bound on circuit size. It does not cover
all tame matroids.

## Formal statement

This is [LPBench P114](https://github.com/lp-bench/lp-bench/blob/936e0c03280192c57d6ece614363eb6987470efb/ProofBench/PROBLEMS/P114/P114.lean):

```lean
theorem P114 {α : Type*} (M N : Matroid α) [M.Finitary] [N.Finitary] (hE : M.E = N.E) :
    M.SatisfiesIntersection N
```

The [LPBench predicate](https://github.com/lp-bench/lp-bench/blob/936e0c03280192c57d6ece614363eb6987470efb/ProofBench/Mathlib_Problems/Combinatorics/Matroid/Intersection.lean)
is written out in [Challenge.lean](Challenge.lean), which imports only Mathlib.
The proof starts independently from [the same definition](NashWilliams/Intersection.lean).
The two declarations named `P114` live in separate module graphs.
Only the challenge contains a `sorry`: it marks the theorem that the
Comparator must check. The solution does not import the challenge.

The first Lean proof targeted LPBench on Lean 4.34.1. This repository
contains the full proof ported to Lean 4.37.0. It does not require an
LPBench checkout. The comparison here is between the two Lean 4.37.0
modules, not a cross-version comparison of Lean libraries.

## Proof map

For an ordered pair $(M,N)$, a *matching* is a basis of $N$ independent
in $M$. One cannot require such a basis of every pair. The proof first
studies when an obstruction called a *hindrance* is absent, then converts
the matching result for those pairs into the intersection statement.

1. **Countable ground sets.** [Waves](NashWilliams/Waves.lean) defines
   the obstructions and matching problem. [Finite](NashWilliams/Finite.lean)
   applies Edmonds' finite intersection theorem inside a finite set while
   keeping the rest of an independent set fixed.
   [Countable](NashWilliams/Countable.lean) proves the countable matching
   result for unhindered finitary pairs, using a version of Joó's extension
   argument.
2. **From countable restrictions to the whole set.**
   [Trace](NashWilliams/Trace.lean) describes which countable sets are
   closed under a rule. The proof must control the remaining pair after
   each matching step, not just find unrelated matchings on small sets.
   [Simultaneous](NashWilliams/Simultaneous.lean) strengthens the induction
   to handle a family of pairs at once. [Induction](NashWilliams/Induction.lean)
   combines the [regular](NashWilliams/Regular.lean) and
   [singular](NashWilliams/Singular.lean) cardinal arguments.
3. **Two applications of the induction.** The first applies to pairs
   whose relevant countable restrictions are unhindered. Applying its
   conclusion to a minor of the reversed pair gives the local matchings
   needed for the second application, for unhindered pairs themselves.
   [Reverse](NashWilliams/Reverse.lean) proves this reduction in
   `NW.two_passes`. [NW.intersection](NashWilliams/Solution.lean) supplies
   the two induction arguments, and [Solution.lean](Solution.lean) exposes
   the result as `P114`.

## Verification

Use a fresh checkout on Linux with Git, Elan and Bubblewrap available to
an unprivileged user. Keep the [toolchain](lean-toolchain) and
[dependency lockfile](lake-manifest.json) unchanged. At the repository root:

```sh
lake comparator --paranoid
```

This builds the challenge and solution, compares the target and checks the
proof with multiple kernels. For a development build and an explicit axiom
audit, run:

```sh
lake build Challenge Solution
printf 'import Solution\n#print axioms P114\n' | lake env lean --stdin
```

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.
The [Comparator configuration](comparator.json) permits exactly these three.
The solution uses [Edmonds' finite intersection theorem](vendor/Matroid/Intersection.lean)
from the [Matroid library](https://github.com/apnelson1/Matroid/tree/3bbec1bcc3d41aa51253b05b3df5173f77240edc).
The 28 required Lean modules are included unchanged in [vendor/Matroid](vendor/Matroid),
with the upstream [Apache-2.0 licence](vendor/LICENSE). This lets Lake build
them from source without fetching the compiled `lakefile.olean` tracked in
the upstream repository. No countable or uncountable intersection theorem
is postulated.

## Sources and automation

The argument builds on work by Attila Joó, in particular
[the countable case](https://doi.org/10.1016/j.aim.2021.107608) and
[Hindrance from a wasteful common independent set](https://arxiv.org/abs/2501.04342v3).
The LPBench team provided the Lean statement and intersection definition.

Tim Gehrunger directed the work and is responsible for this repository.
The informal proof was obtained using [ProofCouncil](https://github.com/eth-sri/proof-council)
with GPT-6.3 Astra as author and critic, and Astra and Gemini 4 Neon on the
council. OpenAI Codex with GPT-6.3 Astra produced the Lean formalization
from the working manuscript *Intersection of two finitary matroids*.
Codex also assisted with the standalone port and verification.

The automated reviews of the manuscript are distinct from the Lean checks.
Neither amounts to independent human peer review. See
[formalization.yaml](formalization.yaml) for sources, scope and attribution.
