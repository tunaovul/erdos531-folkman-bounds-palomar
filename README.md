# Two bounds for Folkman numbers (Erdős #531) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of complete Lean 4 / Mathlib proofs of an
upper bound by a tower of height three and of a lower bound for the Folkman numbers of
[Erdős problem #531](https://www.erdosproblems.com/531).

The Folkman number $F(k)$ is the least $N$ such that every 2-colouring of
$\lbrace 1, \dots, N \rbrace$ contains a set of $k$ distinct positive integers whose nonempty
subset sums are all at most $N$ and all of one colour. Erdős problem #531 asks to estimate $F(k)$.
The known lower bounds are double exponential in $k$, and the upper bounds stated in the literature
are towers whose height grows with $k$, the best of them A. D. Taylor's of 1981, of height
$4k - 3$. Write $`\mathrm{tw}_h(x)`$ for a tower of $h$ twos with $x$ on top, so
$`\mathrm{tw}_0(x) = x`$ and $`\mathrm{tw}_{h+1}(x) = 2^{\mathrm{tw}_h(x)}`$. This entry proves

```math
F(k) \le \mathrm{tw}_3(200k^2) = 2^{2^{2^{200k^2}}} \quad (k \ge 2) \qquad\text{and}\qquad F(k) > \left(\frac{k!\thinspace(k-1)!\thinspace 2^{2^k}}{32 \cdot 4^k}\right)^{1/(k-1)} \quad (k \ge 10).
```

The lower bound is about $`\frac{k^2}{4e^2} 2^{2^k/(k-1)}`$, so the two bounds differ by one
exponential. Whether $F(k)$ is double exponential, the question behind the problem, remains open.
We do not claim that the upper bound is new. That $F(k)$ is at most a tower of bounded height follows
from T. Sanders' paper of 2020, although the paper does not say so, and experts knew it. We have
also been told that stronger bounds are known, without a written source. This entry adds an
explicit bound with a complete Lean proof. Public theorems of Dominic H with OpenAI Codex, from
December 2026, may also give height three with some work. That route is not worked out here. The lower
bound is an incremental improvement on two recent public manuscripts, by Alex Chengyu Li and by
Christ Xu, whose ideas it combines. **No human expert has checked the proofs in words.** The proofs
in words, the referee reports and the literature search are in
[tunaovul/erdos531-folkman-bounds](https://github.com/tunaovul/erdos531-folkman-bounds). This entry
is the Lean verification.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statements

`Challenge.lean` imports Mathlib only:

```lean
namespace Erdos531

theorem folkman_upper_bound : ∀ k : ℕ, 2 ≤ k → ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧
    (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ (fun y => 2 ^ y)^[3] (200 * k ^ 2) ∧
    ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

theorem folkman_lower_bound : ∀ k : ℕ, 10 ≤ k → ∀ N : ℕ,
    (N : ℝ) ^ (k - 1) ≤ (k.factorial * (k - 1).factorial : ℝ) * 2 ^ (2 ^ k) / (32 * (2 ^ k) ^ 2) →
    ¬ ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
      ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

end Erdos531
```

- These are the two statements of `Check.lean` in
  [erdos531-folkman-bounds](https://github.com/tunaovul/erdos531-folkman-bounds/blob/63afb96e6b03cb707c4c3990d0affbd6e0f1ccbb/Check.lean)
  at commit `63afb96`, under new names. The only change is that the tower `2 ^ 2 ^ 2 ^ (200 * k ^ 2)`
  is written `(fun y => 2 ^ y)^[3] (200 * k ^ 2)`, with Mathlib's `Nat.iterate`, as in the
  definition `tw` of the source repository. The two are the same number by definition. The
  statements use no definitions of their own.
- The body after `∀ χ` is the definition `Forces k N` of the open formal-conjectures pull request
  [#8743](https://github.com/google-deepmind/formal-conjectures/pull/8743) by liuhua3251, written
  out. `Forces k N` says that every colouring has a set $A$ of $k$ positive integers with total at
  most $N$ all of whose nonempty subset sums have the same colour. The pull request defines
  $F(k)$ as `sInf {N | Forces k N}`. That number is not used here, because `sInf` of an empty set
  of natural numbers is $0$, so a statement $F(k) \le X$ alone would hold trivially if no $N$
  worked. The upper bound says directly that the tower works. The source repository derives
  $`F(k) \le \mathrm{tw}_3(200k^2)`$ and $N < F(k)$ from the two theorems (`F_le` and `lt_F` in
  `Erdos531FolkmanBounds/Proof.lean`, included here but not part of the challenge).
- The colouring is of all of ℕ, but only the colours of $1, \dots, N$ matter, because every
  nonempty subset sum is positive and at most the total. `¬ ∀ χ, ∃ A, …` says exactly that some
  colouring has no such set.
- `k - 1` is natural subtraction, harmless for $k \ge 10$, and `(2 ^ k) ^ 2` is $`4^k`$.
- The upper bound is useless for small $k$. For $k = 2$ it is $`2^{2^{2^{800}}}`$, while
  $F(2) = 9$. Only the height of the tower matters. The lower bound is about $`2^{115}`$ at
  $k = 10$.

## The bounds

"Height" is the number of exponentials, for a top entry that is polynomial in $k$.

| Upper bound on $F(k)$ | Height | Source | Status |
|---|---|---|---|
| a stack of $4k - 3$ threes | $4k - 3$ | A. D. Taylor 1981, Corollary 3.4 | published |
| $`\mathrm{tw}_{2k-2}(2k+2)`$ | $2k - 2$ | our [earlier repository](https://github.com/tunaovul/erdos531-folkman-tower-lean) | checked in Lean |
| about five exponentials | about 5 | T. Sanders 2020, with the dependence on $k$ tracked by us | our unrefereed estimate. Sanders does not state how his bound depends on $k$ |
| $`\mathrm{tw}_4(300k)`$ | 4 | `Tower4/` of this entry | checked in Lean. It is the base of the next row |
| $`\mathrm{tw}_3(200k^2)`$ | 3 | this entry | checked in Lean |

The last three columns below give $`\log_2`$ of each lower bound, rounded to two decimals.

| Lower bound on $F(k)$ | Source | Range | $k = 15$ | $k = 20$ | $k = 30$ |
|---|---|---|---:|---:|---:|
| $`2^{2^{k-1}/k}`$ | J. Balogh, S. Eberhard, B. Narayanan, A. Treglown and A. Z. Wagner 2017 | $k \ge 2$ | 1092.27 | 26214.40 | 17895697.07 |
| $`c k^2 2^{2^{k-1}/(k-1)}`$ | Christ Xu, May 2026 | $k$ large, $c > 0$ not explicit | $`1178.10 + \log_2 c`$ | $`27602.75 + \log_2 c`$ | $`18512799.88 + \log_2 c`$ |
| $`\lfloor 2^{2^k/(k+4) - 4k^2} \rfloor`$ | Alex Chengyu Li, November 2026 | $k \ge 14$ | 824.63 | 42090.67 | 31577041.88 |
| $`T_k`$, the bound above | this entry | $k \ge 10$ | 2343.54 | 55192.04 | 37025585.16 |

Against Li, the exponent here is larger by 31 percent at $k = 20$ and by 17 percent at $k = 30$,
and the ratio tends to 1. Li already has the leading term $`2^k/k`$ in the exponent, and the gain
here is of second order: the denominator $k - 1$ instead of $k + 4$, and no loss of $`4k^2`$.
Against Xu the leading exponent doubles. Li's theorem also covers more than two colours. Everything
here is for two colours. These comparisons are by hand, not in Lean.

## What is new, and what is not

- **We do not claim that the upper bound is new.** That $F(k)$ is at most a tower of bounded height
  was known to experts before this work. It follows from Sanders' paper of 2020, where the height is
  not stated. We have been told that stronger bounds are known too, and we have no written source for
  them. The new part here is an explicit bound of height three with a complete Lean proof.
  Searches on 16, 18 and 19 December 2026 (arXiv,
  Semantic Scholar, OpenAlex, zbMATH, MathOverflow, erdosproblems.com, GitHub repositories, issues
  and pull requests, and works citing the main papers) had found no stated upper bound of bounded
  height for $F(k)$. Not read: the erdosproblems.com forum thread for #531, which refused
  automated access, the aiXiv site, and a logged-in GitHub code search.
- **Dominic H with OpenAI Codex.** The repository
  [hdPotato34/van-der-waerden](https://github.com/hdPotato34/van-der-waerden) (tag v1.0.0, commit
  `cb453dc`, 17 December 2026) proves in Lean a common approximation theorem and an inverse theorem
  for uniformity norms that are stronger than what our proof uses. It does not mention Folkman
  numbers. With a further argument its common approximation theorem may also give height three. This
  is a possible route only. It is not worked out in their repository or in this one, and the proofs
  here do not use their results.
- **The lower bound is an incremental improvement.** It refines Alex Chengyu Li, *Dyadic Relation
  Rank and Lower Bounds for Finite-Sums Folkman Numbers* (November 2026), and Christ Xu, *A refined
  local lemma lower bound for Folkman's theorem* (May 2026), which should be credited with it. It
  carries out Xu's proposal of an asymmetric local lemma with a binary version of Li's rank. The
  colouring is the one of Balogh et al. 2017.
- **The problem stays open.** The bounds leave a gap of one exponential.

## Layout

- `Challenge.lean`: the two theorems above, with `sorry`.
- `Solution.lean`: the same theorems, each proved by a theorem of the development.
- `Erdos531FolkmanBounds/Statement.lean`: the definitions `SubsetSumsMonochromatic`, `Forces` and
  `tw` and the statements `upperStatement` and `lowerStatement` of the source repository.
- `Erdos531FolkmanBounds/Proof.lean`: `upper_bound` and `lower_bound`, which translate between the
  finite sets of the statements and the injective tuples `a : Fin k → ℕ` of the developments, and
  the corollaries `F_le` and `lt_F`.
- `Erdos531FolkmanBounds/Tower4/` (138 files): $`F(k) \le \mathrm{tw}_4(300k)`$, ending in `folkman`
  in `Tower4/Folkman.lean`.
- `Erdos531FolkmanBounds/Tower3/` (80 files): the step to height three, ending in `folkman3` in
  `Tower3/Folkman3.lean`.
- `Erdos531FolkmanBounds/Lower/` (13 files): the lower bound, ending in `folkman_lower` in
  `Lower/Folkman.lean`. `Lower/LocalLemma.lean` proves the asymmetric Lovász local lemma for finite
  product spaces.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

The development is about 22,000 lines. Its comments cite the papers of the source repository by
working name (REPORT7, 531C, 531D) and line, see
[papers/README.md](https://github.com/tunaovul/erdos531-folkman-bounds/blob/main/papers/README.md).

## The proofs

The proofs in words are in
[papers/](https://github.com/tunaovul/erdos531-folkman-bounds/tree/main/papers). In brief:

- **Upper bound.** The argument follows the scheme of T. Sanders. In a 2-colouring of
  $\lbrace 1, \dots, n \rbrace$ with no monochromatic set of $k$ generators, both colours have
  density at least $1/(10k^4)$ on every homogeneous progression of length at least $k(k+1)$. The
  generators are built one level at a time inside nested arithmetic progressions, and the largest
  density of each colour on translates of the current progression serves as a potential. At each
  level either the lower generators extend in a positive fraction of cases, or one colour gains
  density $`2^{-20k}`$ on a shorter progression, and the construction restarts there. REPORT7
  (`Tower4/`) proves a local inverse theorem whose bias exponent is single exponential in the
  degree, which gives $`\mathrm{tw}_4(300k)`$. 531C proves a reflection inequality that makes the
  number of restarts single exponential, and 531D proves the moment inequality that it needs, by an
  alignment lemma (`Tower3/`). Together they give $`\log \log \log F(k) \le 200k^2`$.
- **Lower bound.** Give each odd $q$ an independent fair bit $`X_q`$ and colour $`2^j q`$ by
  $`X_q + j \bmod 2`$, as Balogh et al. do. Only sets with distinct subset sums can be monochromatic,
  and such a set is monochromatic with probability $`2^{1-|Q(A)|}`$, where $`Q(A)`$ is the set of
  odd parts of its subset sums. A rank $d$ over $`\mathbb{F}_2`$ of the relations between subset
  sums gives $`|Q(A)| \ge 2^k - 2^d`$, the sets of each rank are counted, and the asymmetric local
  lemma, with weights depending on the rank, gives a colouring with no monochromatic set as soon as
  the hypothesis on $N$ holds (`Lower/`).

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and both theorems use exactly `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and AI use

The proofs in words and the Lean proofs were produced by GPT-6.3 Astra (OpenAI), run in a sandbox
through the Codex CLI. Claude Fable 5.2 (Anthropic) refereed the papers behind the step to height
three and the lower-bound paper, in sessions that had not written them. The paper behind `Tower4/`
had referees from the Astra family only, so for it the Lean proof is the only independent check.
Claude Opus 5.5 (Anthropic) drafted the Lean statements, which the human maintainer approved before
they were proved, rebuilt the Lean proofs from source, ran the literature searches for the upper
bound and prepared this entry and the source repository. The human maintainer chose the direction
and decided on publication. No human wrote the mathematics or the Lean proofs, and a reading by a
human expert would be very welcome. See `formalization.yaml` for details.

## References

- J. Balogh, S. Eberhard, B. Narayanan, A. Treglown, A. Z. Wagner, *An improved lower bound for
  Folkman's theorem*, Bull. Lond. Math. Soc. 49 (2017) 745–747.
  [arXiv:1703.02473](https://arxiv.org/abs/1703.02473).
- P. Erdős, J. Spencer, *Monochromatic sumsets*, J. Combin. Theory Ser. A 50 (1989) 162–163.
- Dominic H, with OpenAI Codex, *A double exponential bound for arithmetic progressions in dense
  sets*, [github.com/hdPotato34/van-der-waerden](https://github.com/hdPotato34/van-der-waerden),
  tag v1.0.0, commit `cb453dc` (17 December 2026).
- Alex Chengyu Li, *Dyadic Relation Rank and Lower Bounds for Finite-Sums Folkman Numbers*
  (November 2026),
  [github.com/crabsatellite/erdos-531-folkman-lower-bound](https://github.com/crabsatellite/erdos-531-folkman-lower-bound).
- T. Sanders, *Bootstrapping partition regularity of linear systems*, Proc. Edinb. Math. Soc. 63
  (2020) 630–653. [arXiv:1904.07581](https://arxiv.org/abs/1904.07581).
- A. D. Taylor, *Bounds for the disjoint unions theorem*, J. Combin. Theory Ser. A 30 (1981)
  339–344.
- Christ Xu, *A refined local lemma lower bound for Folkman's theorem* (May 2026),
  [github.com/Chr4st/Erdos-531-](https://github.com/Chr4st/Erdos-531-).
- [Erdős problem #531](https://www.erdosproblems.com/531).

## Licence

Apache-2.0 (`LICENSE`). The definitions `SubsetSumsMonochromatic`, `Forces` and `F` in
`Erdos531FolkmanBounds/Statement.lean` and `Proof.lean` are copied from formal-conjectures pull
request #8743 (Apache-2.0, copyright The Formal Conjectures Authors).

## Port from the source repository

This repository is a port of
[erdos531-folkman-bounds](https://github.com/tunaovul/erdos531-folkman-bounds) at commit `63afb96`
(Lean v4.33.1, Mathlib `v4.33.1`) to Lean v4.35.0, Mathlib `v4.35.0` and the module system. No
statement and no proof idea was changed. The kinds of change are:

- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.
- Three Mathlib renames: `Finset.prod_le_one`, `Finset.prod_le_prod` and `Finset.one_le_prod`
  with nonnegativity hypotheses are now `Finset.prod_le_one₀`, `Finset.prod_le_prod₀` and
  `Finset.one_le_prod₀` (13 places).
- The deprecated `if_pos`, `if_neg`, `if_true` and `if_false` are replaced by `ite_eq_left`,
  `ite_eq_right`, `ite_true` and `ite_false`, which have the same statements (78 places).
- The deprecated `mul_le_one₀`, which has no replacement, is replaced by its own one-line proof
  (one place, `Tower4/Term.lean`).
- The deprecated module `Mathlib.Data.Real.Basic` is replaced by `Mathlib.Basic.Real.Basic`
  (`Lower/LocalLemma.lean`).
- `Tower4/Stmt.lean`, the root of `Tower4/`, also imports `Mathlib.Algebra.BigOperators.Field`,
  where `Finset.sum_div` now lives. The old imports no longer bring it in.

The text of the proofs is otherwise unchanged.
