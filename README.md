# When do recurring differences have bounded gaps?

**Stefan Creadore** · Responsible project author and maintainer

OpenAI Codex (GPT-6) developed the arguments and the Lean 4 proofs.

[Read the preprint](paper/recurring-differences.pdf) ·
[LaTeX source](paper/main.tex) ·
[Lean proof](Solution.lean) ·
[Experiment results](experiments/results.json) ·
[Isolated spikes](experiments/spikes.json) ·
[Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49672918649)

For a set A of natural numbers, write D(A) for the integers d having infinitely
many ordered representations d = a − b with a,b in A. [Erdős problem 332](https://www.erdosproblems.com/332)
asks for sufficient conditions on A for D(A) to meet every interval of some
fixed positive integer length. Here are two answers. The first characterizes
all such A. The second gives a quantitative test on finite configurations
inside A, with sparse examples attaining its bound.

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/332.lean)
leaves the condition to be supplied and its significance to human judgment.
We use the same signed differences, natural numbers including zero and half-open
windows. We make no claim of historical priority or of an editorial decision
to close the problem. Novelty is unknown.

## 1. A packing criterion

Pick strictly increasing natural shifts tᵢ and any natural cutoffs rᵢ.
For each i = 0,1,… take all the integer intervals

    [a + tᵢ, a + tᵢ + i]    for a in A with a ≥ rᵢ.

Call their union Tᵢ. The criterion is that **every choice forces two distinct
Tᵢ to intersect**. This condition uses only translates of A and deletion of
initial segments. It applies even when A has zero upper Banach density.

Theorem `erdos_332` proves sufficiency. Theorem `packing_iff` gives equivalence.
For necessity, suppose every M consecutive integers meet D(A). Pick a
recurring difference in the window starting at t₍ₘ₊₁₎ − tₘ, where m = M.
Only finitely many of its representations fail one of the two cutoffs,
since fixing either coordinate determines the other. Any remaining pair
makes Tₘ and Tₘ₊₁ overlap.

For the converse, `pack_of_unbounded` allows **any** prescribed widths wᵢ.
If bounded gaps fail, symmetry gives arbitrarily long holes in the
nonnegative part of D(A). Each finite hole has only finitely many witness
pairs altogether. Suppose the last shift is p and the largest width through
the next step is W. Take a hole [s, s + p + 2W + 1] and put the next shift
at p + W + s + 1. An overlap with any earlier interval would require an
old point minus a new point in that hole. Put the new cutoff beyond every
second coordinate of its finitely many witnesses. Recursion gives disjoint
unions, in particular for wᵢ = i. This argument includes finite and empty A.

## 2. A finite geometric test

A block selects finitely many elements of A. A point has span and peak zero.
Join two ordered blocks by a jump g from the last point of the first to
the first point of the second. Require g to dominate both child peaks and

    g ≤ s + E(s),    where s is the shorter child span.

The peak of the parent is g. Span means last minus first. A may have other
points anywhere. The shapes need not repeat.

If E is bounded by a positive integer K and arbitrarily wide blocks occur
beyond every cutoff, **every K consecutive integers meet D(A)**
(`blocks_bound`). No monotonicity of E is needed for this implication.

The key finite step is `cross`. Take two blocks X and Y, each with peak at
most the other's span plus K. Any integer window [z,z+K) meeting the
difference of their hulls contains an actual difference x − y from A in
those hulls. Split the side with the larger peak. If it is X, write b,c
for the endpoints of the split and u,v for the ends of Y. If z ≤ b − u,
recurse on the left child. Otherwise c − v ≤ b − u + K < z + K, so the
right child works. The child's peak is controlled by the parent peak.
The opposite peak is controlled by the shorter child span plus K by the
join rule. Splitting Y reverses the order of the children. The sum of the
spans decreases until both are points.

Apply this to a block against itself, with span at least |z| and as far out
as desired. If no integer in the window recurred, all its finitely many
pairs would lie below a common cutoff, a contradiction.

## 3. Exact threshold and sparse examples

Let E be nondecreasing with E(0) positive. Start with R₀ = {0}, W₀ = 0 and set

    Rₙ₊₁ = Rₙ ∪ (2Wₙ + E(Wₙ) + Rₙ)
    Wₙ₊₁ = 3Wₙ + E(Wₙ).

Take A to be the union of the Rₙ. The two copies have jump Wₙ + E(Wₙ).
Right copies give arbitrarily wide blocks arbitrarily far out
(`example_blocks`). No difference of two points of A lies strictly between
Wₙ and Wₙ + E(Wₙ) (`example_gap`). Indeed, a pair lying in the same copy
reduces to a lower stage, while a pair crossing a later split has absolute
difference at least that jump. Points already in Rₙ have distance at most Wₙ.

As Wₙ ≥ n, testing the K-window starting at Wₙ + 1 forces K ≥ E(n).
Thus K works for this particular A exactly when it bounds E (`optimal`).
Consequently, the block hypothesis guarantees bounded gaps for every A
exactly when E is bounded (`sharp`). Even arbitrarily slow unbounded growth
of a nondecreasing positive allowance can destroy the conclusion.

Every window of Wₙ + 1 consecutive naturals contains at most 2ⁿ points
and 2Wₙ + 1 ≥ 3ⁿ (`sparse`). Such a window meets at most one child at any
later split. Descending leaves a subset of one translate of Rₙ.
For E identically one, the first three nontrivial stages have spans 1, 4,
13 and the union consists of numbers with ternary digits 0 and 1.
Every signed integer recurs (`full`).

The finite bounds give zero upper Banach density. Partition any long
interval into windows of length Wₙ + 1 and one possible remainder.
For fixed n, the limiting upper proportion, uniformly
in the starting point, is at most 2ⁿ/(Wₙ + 1) ≤ 2(2/3)ⁿ. Let n tend to
infinity. The supplementary proof in [Density.lean](Density.lean) gives a direct
integer estimate for every tolerance 1/m.

## 4. Arbitrary allowances

The exact condition for the block hypothesis to force bounded gaps for
every A is **E(0) = 0 or E is bounded**. In the first case no two points
can be joined, so the implication is vacuous. In the other cases there
is no need to assume that E is nondecreasing.

An unbounded E can have isolated spikes that the earlier recursion
misses. To reach a spike, start with a block of span W and peak p with
0 < p < W. Append copies using jumps p and then p + 1. Each copy adds
W + p or W + p + 1 to the span, so every span s ≥ W + (W + p)² is
attainable. Join two copies of this enlarged block with a jump s + E(s).
No distance lies strictly between s and s + E(s). All subsequent jumps
are at least as large, preserving the hole. Choosing successively larger
spikes creates arbitrarily long holes in the difference set itself.
Theorem 7.1 and [Arbitrary.lean](Arbitrary.lean) give the full proof.

In fact every set whose recurring differences have unbounded gaps has
zero upper Banach density. For m ≥ 1 take 2m disjoint translated tails
of width zero. Bound their shifts by T and their cutoffs by R. A window of length
H with C points of A gives 2m(C − R) ≤ H + T by disjointness. For
H ≥ T + 2mR this gives C ≤ H/m, uniformly in the starting point.

## Context and provenance

The [problem wiki](https://erdosproblems.ai/wiki/problems/integer_sequences/E0332)
summarizes the positive upper density theorem of Stewart and Tijdeman and
the positive upper Banach density approach. The [working report on 332](https://erdosproblemaday.com/report/332)
discusses packing finitely many translates and realizing arbitrary positive
recurring differences at zero upper Banach density. We adapt the packing
idea by varying the widths and cutting off each copy separately. The
geometric test addresses the distinct question of which local configurations
force a uniform bound.

In the language of [Protasov, §3](https://arxiv.org/pdf/1210.0696),
D(A) is the combinatorial derivation in the integers and the target property
is Δ-largeness. Almost P-smallness concerns infinitely many translates with
pairwise finite intersections. With fixed width zero such intersections
can be removed successively by cutoffs. Here is why the increasing
widths matter. For n ≥ 1 place pairs at 10ⁿ and 10ⁿ + dₙ, where dₙ is
twice the exponent of 2 in n plus one. Each positive odd distance occurs
infinitely often, and consecutive pairs grow arbitrarily far apart. Thus
D(A) consists of zero and all odd integers. Distinct even translates meet
only finitely often, although D(A) has bounded gaps. This illustrative
example is informal. The split argument is related in spirit to
the Newhouse gap lemma as discussed by [Han Yu, §3.3](https://doi.org/10.1017/etds.2022.2).
All eleven compared statements are proved directly in Lean from Mathlib.

## Reproducing the paper

The [mechanically checked proof revision](https://github.com/Eldergenix/erdos-332/tree/1c8a3ac7c1c831868746642081482ea42ea705c2)
contains the eleven claims described in Section 11. Four supplementary
theorems passed local Lean checks after that submission.
[Profiles.lean](Profiles.lean) proves that a prescribed sequence of widths
detects bounded gaps for every set if and only if it is unbounded
(`Erdos332.Profiles.profile_iff`). [Arbitrary.lean](Arbitrary.lean) treats
every allowance (`Erdos332.Arbitrary.classification`).
[Density.lean](Density.lean) proves both zero-density assertions
(`Erdos332.example_zero` and
`Erdos332.zero_of_unbounded`).

Run the following from the repository root with Python 3.10 or later.
Both scripts use only the standard library. The comparisons check the
full integer output against the recorded results.

```sh
python3 experiments/check.py > /tmp/erdos332-results.json
diff -u experiments/results.json /tmp/erdos332-results.json
python3 experiments/spikes.py | diff -u experiments/spikes.json -
```

The tests exhaust all 262,144 ordered pairs of normalized sets of span at
most nine. The largest jump reached the bound in 29,911 cases and exceeded
it in none. Two controls remove hypotheses. Four recursively constructed
families are also checked through stage nine. The isolated spike experiment
reaches spans 16 and 8,192, with jumps of 5 and 14 in the differences.

The figure is included in [paper](paper) and can be regenerated with
`python3 experiments/diagram.py` using ReportLab 4.4.10. Compile with
`cd paper && tectonic main.tex` or run pdfLaTeX twice on `main.tex`.
The LaTeX source and `rows.pdf` together form the submission source.
The resulting paper is a preprint. No arXiv identifier is claimed.

## Checking the proof

With the pinned Lean toolchain and Mathlib cache available, run

```sh
lake build Challenge Solution
lake env lean Profiles.lean
lake env lean Arbitrary.lean
lake env lean Density.lean
```

[Challenge.lean](Challenge.lean) intentionally omits the eleven proofs for
comparison. [Solution.lean](Solution.lean) contains all proofs and prints
their axiom dependencies. [comparator.json](comparator.json) selects all
eleven statements and permits only propositional extensionality, classical
choice and quotient soundness.

Stefan Creadore requested the project and accepted responsibility. Codex
selected the problem, used the sources above, developed the mathematics,
formalized it and prepared the repository. There has been no independent
human peer review. See [formalization.yaml](formalization.yaml) for details.
The [Apache 2.0 license](LICENSE) applies. The two target definitions are
adapted from the Formal Conjectures Authors.
