# Erdős problem #41 for even h in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos41-even-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos41-even-lean/actions/workflows/lean_action_ci.yml)

A complete Lean 4 / Mathlib proof of the even case of
[Erdős problem #41](https://www.erdosproblems.com/41): for every $k \ge 1$, an infinite
$B_{2k}$ set $A \subseteq \mathbb{N}$ satisfies
$\liminf_{N\to\infty} |A \cap [1,N]| / N^{1/(2k)} = 0$. The theorem is due to Erdős ($h = 2$),
Nash ($h = 4$) and Chen (every even $h$). The odd case, which contains the question for $h = 3$ as
Erdős posed it, is open.

## The theorem

Call $A \subseteq \mathbb{N}$ a $B_h$ set if any two multisets of $h$ elements of $A$ with the same
sum are equal. Summands may repeat. For every $k \ge 1$ and every infinite $B_{2k}$ set $A$,

$$\liminf_{N\to\infty} \frac{|A \cap \{1,\dots,N\}|}{N^{1/(2k)}} = 0.$$

Counting gives an upper bound of this order. The $h$-multisets of $A \cap [1,N]$ number at least
$|A \cap [1,N]|^h / h!$ and have distinct sums at most $hN$, so $|A \cap [1,N]| \le C_h N^{1/h}$
for every $N$. The theorem says that for even $h$ no infinite $B_h$ set stays within a constant
factor of this bound for all large $N$.

For $k = 2$: the powers of $5$ form a $B_4$ set, because a sum of four of them, written in base $5$,
has digits that record how often each power was used. This set is much sparser than $N^{1/4}$. The
theorem says that no infinite $B_4$ set has at least $\varepsilon N^{1/4}$ elements in $[1,N]$ for
every large $N$, whatever $\varepsilon > 0$.

```lean
def statement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ A : Set ℕ, Erdos41.NtupleCondition A (2 * k) → A.Infinite →
    Filter.atTop.liminf
      (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / (2 * k : ℝ))) = 0

theorem Erdos41Even.erdos41_even : Erdos41Even.statement
```

`Erdos41.NtupleCondition A n` is the predicate used in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
for Erdős #41: two multisets of `n` elements of `A` with the same sum are equal. The `liminf` has
the same form as in formal-conjectures' `erdos_41`, the case $h = 3$. For $k = 1$ the statement is
Erdős's theorem on Sidon sets. The set $A$ may contain $0$, which changes nothing, since the count
starts at $1$. Lean's `liminf` on $\mathbb{R}$ is $0$ by convention when the set of eventual lower
bounds is unbounded. The counting bound above keeps the ratio bounded, so here `liminf` has its
usual meaning.

## Background

Erdős asked whether an infinite set $A \subseteq \mathbb{N}$ whose triple sums $a+b+c$ are distinct
(up to order) must satisfy $\liminf |A \cap [1,N]| / N^{1/3} = 0$. This is problem #41 on
erdosproblems.com. Erdős had proved the analogue for pairwise sums. Guy (problem C11) reports that
Erdős offered \$500 for the general question, whether the same holds for $B_h$ sets for every
$h \ge 2$. The prize is for that question, which is open. This repository does not settle it.

The even case is known. Write $A(N) = |A \cap [1,N]|$. Nash (1989) proved
$\liminf A(N) (\log N)^{1/4} / N^{1/4} < \infty$ for $B_4$ sets. Chen (1993) proved
$\liminf A(N) (\log N / N)^{1/(2k)} < \infty$ for every $B_{2k}$ set, which is stronger than the
statement above. The erdosproblems.com page cites Chen's 1996 note on $B_{2k}$ sequences for this
case. Rackham and Šarka (2010) gave a short complete proof that extends to $B_{2k}$ sets in
$\mathbb{N}^d$. For odd $h \ge 3$ no such result is known.

## The proof

The formalization follows the proof of Rackham and Šarka (Theorem 3.1, case $d = 1$), adapted to
the statement $\liminf = 0$. Write $h = 2k$ and suppose that $A(N)^h \ge \delta N$ for all
$N \ge M_0$, with $\delta > 0$.

1. A trivial bound. The $h$-multisets of $A \cap [1,N]$ have distinct sums at most $hN$, so
   $A(N)^h \le h!\thinspace (hN + 1)$.
2. Blocks. Fix $v$ and put $n = v^{2k-1}$. Sort the $k$-multisets $X$ of $A \cap [1, vn]$ into
   blocks by $\lfloor \Sigma X / (kn + 1) \rfloor$ and let $c_i$ be the size of block $i$. The
   first $j$ blocks contain every $k$-multiset of $A \cap [1, jn]$, so
   $(c_0 + \dots + c_{j-1})^2 \ge (\delta n / k!^2)\thinspace  j$ for $1 \le j \le v$.
3. An energy bound. $\sum_i c_i^2 \le K n$, with $K$ depending only on $k$. Two multisets in the
   same block with no common element are determined by the difference of their sums, by the
   $B_{2k}$ property. Pairs with a common element are few by step 1.
4. Summation by parts. If $c_i \ge 0$ and $(c_0 + \dots + c_{j-1})^2 \ge b j$ for all $j \le v$,
   then $\sum_{i< v} c_i^2 \ge (b/4) H_v$, where $H_v$ is the $v$-th harmonic number.
5. Steps 2 to 4 give $\delta H_v \le 4\thinspace k!^2 K$ for every large $v$, which is false since
   $H_v \to \infty$. So for every $\varepsilon > 0$ the ratio is below $\varepsilon$ infinitely
   often. The ratio is nonnegative, and this gives `liminf = 0` in Lean's sense.

Compared with the published proof, multisets are counted directly, so no set of sums and no passage
from $B_{2k}$ to $B_k$ is needed, and summation by parts with Cauchy–Schwarz is one induction. The
proof does not use the hypothesis that $A$ is infinite.

The proof is `Erdos41Even.erdos41_even` in `Erdos41Even/Proof.lean`, with the counting lemmas in
`Erdos41Even/Count.lean`, the energy bound in `Erdos41Even/Energy.lean` and the analytic lemmas in
`Erdos41Even/Analytic.lean` (about 640 lines in all). The only axioms used are the standard three:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean and depends on
formal-conjectures, which brings in Mathlib.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

CI runs the same steps and fails unless the list of axioms is exactly the three above.

## How it was made

This proof was produced by Claude agents (Anthropic) in a workflow I set up. I chose the target
and approved the Lean statement before any proving began. The agents gathered the literature,
checked each lemma numerically, and wrote the proof in parts. The workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public proof repositories are searched for earlier formalizations before anything is published.

The mathematics is Chen's, Nash's and Rackham–Šarka's. This repository contributes the formal
proof. A search in December 2026 (GitHub code search, formal-conjectures, Left to Solve, the
Palomar registry, the erdosproblems.com forum) found no earlier Lean formalization of the even case.
Corrections are welcome.

## Related formalizations

- The case $h = 2$, Erdős's theorem for Sidon sets, is proved in Lean in
  [laughingbear/erdos-sidon-liminf-lean](https://github.com/laughingbear/erdos-sidon-liminf-lean),
  linked from formal-conjectures
  [PR #8280](https://github.com/google-deepmind/formal-conjectures/pull/8280).
- formal-conjectures states the open case $h = 3$ as `Erdos41.erdos_41` and the case $h = 2$ as
  `Erdos41.erdos_41.variants.pairwise`, in
  [`FormalConjectures/ErdosProblems/41.lean`](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/41.lean).
  It has no statement for even $h \ge 4$. The statement here reuses its `Erdos41.NtupleCondition`.

## References

- S. Chen, *On Sidon sequences of even orders*, Acta Arith. 64 (1993), 325–330.
  [doi:10.4064/aa-64-4-325-330](https://doi.org/10.4064/aa-64-4-325-330)
- S. Chen, A note on $B_{2k}$ sequences, J. Number Theory 56 (1996), 1–3.
  [doi:10.1006/jnth.1996.0001](https://doi.org/10.1006/jnth.1996.0001)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, problem C11.
- J. C. M. Nash, On $B_4$-sequences, Canad. Math. Bull. 32 (1989), 446–449.
  [doi:10.4153/CMB-1989-064-2](https://doi.org/10.4153/CMB-1989-064-2)
- L. Rackham and P. Šarka, $B_h$ sequences in higher dimensions, Electron. J. Combin. 17 (2010),
  R35. [doi:10.37236/306](https://doi.org/10.37236/306)
- A. Stöhr, *Gelöste und ungelöste Fragen über Basen der natürlichen Zahlenreihe. II*,
  J. Reine Angew. Math. 194 (1955), 111–140. (Erdős's result for $h = 2$.)
- [Erdős problem #41](https://www.erdosproblems.com/41)

## License

Apache License 2.0.
