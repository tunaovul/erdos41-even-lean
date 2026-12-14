import FormalConjectures.ErdosProblems.«41»

/-!
# Erdős Problem #41 for even `h`

Let `k ≥ 1` and let `A ⊆ ℕ` be an infinite set in which the sum of `2k` elements determines the
summands (a `B_{2k}` set). Then
`liminf_{N → ∞} |A ∩ [1, N]| / N ^ (1 / (2k)) = 0`.

`Erdos41.NtupleCondition A n` (two multisets of `n` elements of `A` with the same sum are equal)
is taken from google-deepmind/formal-conjectures at commit 54914c8e,
`FormalConjectures/ErdosProblems/41.lean`. The `liminf` has the same form as in `Erdos41.erdos_41`,
the open case `h = 3`.

Edge cases:
* `k = 1` is the case `h = 2` proved by Erdős. formal-conjectures states it as
  `Erdos41.erdos_41.variants.pairwise`, with `√N` in place of `N ^ (1 / 2)`.
* `k = 0` is excluded. The condition is then empty and every set satisfies it.
* Summands may repeat. Multisets record multiplicities, so `1 + 3 = 2 + 2` shows that `{1, 2, 3}`
  is not a `B_2` set.
* `0 ∈ A` is allowed and harmless. The count starts at `1`, and `A \ {0}` is again an infinite
  `B_{2k}` set with the same counting function.
* Lean's `liminf` on `ℝ` is `0` by convention when the set of eventual lower bounds is unbounded,
  for example when the ratio tends to infinity. Here the ratio is bounded, since
  `|A ∩ [1, N]| ^ (2k) ≤ (2k)! (2kN + 1)`, so the `liminf` is the usual one and the statement is
  not vacuous.

## References

* S. Chen, *On Sidon sequences of even orders*, Acta Arith. 64 (1993), 325–330.
* S. Chen, *A note on `B_{2k}` sequences*, J. Number Theory 56 (1996), 1–3.
* J. C. M. Nash, *On `B_4`-sequences*, Canad. Math. Bull. 32 (1989), 446–449.
* L. Rackham and P. Šarka, *`B_h` sequences in higher dimensions*, Electron. J. Combin. 17 (2010),
  R35, Theorem 3.1.
-/

namespace Erdos41Even

def statement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ A : Set ℕ, Erdos41.NtupleCondition A (2 * k) → A.Infinite →
    Filter.atTop.liminf
      (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / (2 * k : ℝ))) = 0

end Erdos41Even
