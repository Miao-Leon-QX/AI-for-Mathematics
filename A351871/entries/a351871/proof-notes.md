# One-Step Odd Bounds and the Exact Overshoot Criterion

**An algebraic and Lean-verified analysis of OEIS A351871**  
Qixin Miao, [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)  
AI for Math, version 0.1.0

## Abstract

For distinct positive inputs with gcd at least 2 in the recurrence of OEIS A351871, an algebraic identity expresses the scaled difference from the one-step upper bound as a sum of two nonnegative terms. The next term exceeds the larger input precisely when both terms vanish. The identity, the sharp upper bound, and preservation of a common odd upper bound are formalized in Lean 4. This note also records how the estimate enters a conditional reduction of the bounded-return problem.

## Recurrence and theorem

For consecutive positive terms $a,b$, write $g=\gcd(a,b)$ and set $z=g+(a+b)/g$. The quotient is integral because $g$ divides both terms. The state $(a,b)$ evolves to $(b,z)$. The recurrence is recorded in OEIS A351871 \[1\].

**Theorem.** Order the inputs as $0<m<M$ and suppose $g=\gcd(m,M)\ge 2$. Then $z\le M+1$ and

$$z>M\quad\Longleftrightarrow\quad g=2\ \land\ M=m+2.$$

Thus $z$ exceeds $M$ exactly when the inputs are consecutive even integers, and in that case $z=M+1$. Every odd integer $B\ge M$ satisfies $z\le B$.

## Proof

Multiplying the recurrence by $g$ gives $gz=g^2+m+M$. Rearrangement yields the identity

$$g(M+1-z)=(g-2)(M-g)+(M-m-g).$$

Because $g$ divides the positive difference $M-m$, we have $M-m\ge g$. Also, $g\le m<M$ because $g$ divides $m$. Thus $g-2\ge0$, $M-g>0$, and $M-m-g\ge0$. Since $g>0$, the identity gives $z\le M+1$.

If $z>M$, integrality gives $z=M+1$. Both summands on the right must then vanish. Since $M-g>0$, the first gives $g=2$, and the second gives $M-m=g$. Conversely, setting $g=2$ and $M=m+2$ makes both summands zero, so $z=M+1$. These conditions describe consecutive even integers. Indeed, $\gcd(m,m+2)=\gcd(m,2)=2$ for even $m$.

If $M$ is odd, then $g$ is odd and at least 3. The product on the right is strictly positive, so $z\le M$. For an odd $B\ge M$, use this bound when $B=M$ and use $z\le M+1\le B$ when $B>M$.

## Application to the bounded-return problem

Write $s_n=(a_n,a_{n+1})$ with $s_0=(x,y)$. The formula for $z$ is symmetric in the two inputs. Iteration uses ordered states because it retains the second input in the first position of the next state. For example, the first four states after $(4,6)$ are $(6,7)$, $(7,14)$, $(14,10)$, and $(10,14)$. The last two have the same entries in different orders and lead to different successors.

### An orbit tail without coprime pairs

If a positive state is $(a,a)$, the next state is $(a,a+2)$, whose gcd is $\gcd(a,2)$. When $a$ is odd, this state is coprime. When $a$ is even, the following state is $(a+2,a+3)$, which is coprime. Accordingly, every state in a tail that avoids coprime pairs has distinct entries and gcd at least 2. Choose an odd $B$ that bounds both entries at the start of the tail. The one-step estimate then preserves the bound throughout the tail. The original Lean file records this conditional conclusion as `bounded_without_coprime_pair`.

### The conditional reduction

The parent step H2 asks whether, for every positive start with at least one even entry, there is a bound $B$ depending on the start such that

$$\exists B\in\mathbb N,\quad \forall N\in\mathbb N,\quad \exists n\ge N\ \text{such that}\ a_n\le B.$$

The reduction considers whether coprime states occur arbitrarily late. If they cease, the tail bound gives the required returns. Otherwise, restart at a coprime state. Every state contains an even entry. Indeed, an even second entry persists in the next state. If the second entry is odd and the first is even, both the gcd and the quotient are odd, so the next term is even. At a coprime restart exactly one entry is even, giving either the odd-even or the even-odd order. Coprime states still occur arbitrarily late after the restart.

The archived declaration `main` proves the parent H2 from two bounded-return hypotheses, one for each parity order of such restarts. Both hypotheses remain to be established in this reduction. The target statement and the archived submission are recorded separately \[2, 4\].

## Computational checks

The Python implementation uses arbitrary-precision integer arithmetic and evaluates both sides of the signed identity. It also evaluates the recurrence and the identity for coprime or equal positive inputs. The Boolean field `bound_applies` identifies the distinct inputs with gcd at least 2. The `demo` command produces the following examples.

| Inputs $(m,M)$ | $g$ | $z$ | Identity | Interpretation |
|---|---:|---:|---:|---|
| $(4,6)$ | 2 | 7 | $0=0$ | The sharp bound $M+1$ is attained. |
| $(6,10)$ | 2 | 10 | $2=2$ | The gap is four and $z=M$. |
| $(3,9)$ | 3 | 7 | $9=9$ | The larger input is odd and $z<M$. |

### Enumeration and ordered states

Enumeration over $1\le m<M\le100$ checks the identity for all 4,950 distinct unordered pairs. Of these, 1,907 meet the gcd hypothesis, including 444 with odd $M$. Within the eligible set, the 49 observed overshoots are exactly $(2,4),(4,6),\ldots,(98,100)$. The run records zero failures of the identity, the bound $M+1$, preservation of the least common odd upper bound, or the overshoot criterion. The least odd integer at or above $M$ suffices for the numerical bound check because every common odd upper bound is at least as large.

The orbit routine detects repeated ordered states. From $(1,2)$, using zero-based indices, the first repeated state occurs at index 3178 and first appeared at index 277. The resulting cycle has period 2901.

### Reproducing the computations

Run the following commands from the archive root with Python 3.10 or later.

```bash
python3 -m ai_for_math a351871 demo
python3 -m ai_for_math a351871 step 4 6
python3 -m ai_for_math a351871 scan --limit 100
python3 -m ai_for_math a351871 orbit 4 6 --steps 4
python3 -m unittest discover -s tests -v
```

If the requested step limit is reached before any ordered state recurs, `orbit` returns `null` for `cycle`. The `entries/a351871/evidence/` directory contains the observed output and test records. The Lean declarations below establish the general results. To reproduce the formal checks, run `python3 scripts/verify_lean.py` from the archive root after setting up the environment described in `README.md`.

## Formal verification and relation to prior work

The three standalone results and the recurrence equivalence are named declarations in the namespace `AIForMath.A351871`.

| Declaration | Formal statement |
|---|---|
| `difference_identity` | The displayed identity in the signed integers. |
| `bound_and_overshoot_iff` | The sharp one-step bound and the exact overshoot criterion. |
| `preserves_odd_cap` | Preservation of any common odd upper bound under the theorem's hypotheses. |
| `nextTerm_eq_official` | Equality of the standalone formula and the next term of the platform recurrence for natural-number inputs. |

The audit used Lean 4.33.1 and Mathlib v4.33.1. The first three declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The `rfl` proof of the recurrence equivalence requires no axioms. The pinned Left to Solve checker returned `accepted` with type `reduction` for the original 244-line Lean submission to parent step H2. The archive records the verdict, axiom reports, dependency revisions, and source checksums.

### Relation to the earlier derivation

In PR #216707, Kishan Bagaria writes the inputs as $gu$ and $gv$ and treats $g=2$ and $g\ge3$ separately to obtain the same odd upper bound. The earlier development also establishes arbitrarily late coprimality in every positive orbit by descent and a finite check for small initial pairs \[3\]. This excludes an orbit tail without coprime states. Coprime pairs themselves can be arbitrarily large, as $(2k,2k+1)$ illustrates.

This entry derives the bound and its exact equality criterion from a single signed identity and formalizes them as standalone Lean declarations. Codex assisted with the derivation, implementation, and preparation of this note.

### References

1. The On-Line Encyclopedia of Integer Sequences. A351871 and Robert Gerbicz’s 2022 conjecture. [OEIS entry](https://oeis.org/A351871)
2. Left to Solve. A351871 (Sudharsan Rajendiran) and parent reduction H2 (`@neurofoo`). [Problem](https://lefttosolve.com/p/oeis-a351871) · [Step H2](https://lefttosolve.com/p/oeis-a351871.R1.H2)
3. Kishan Bagaria, PR #216707. `no_units_step_bound` and `coprime_pairs_recur`. [Lean source](https://github.com/KishanBagaria/open-math-agents/blob/1dd5d64f257f3c9af689b4c41ad7845ef76c3e9a/reductions/oeis-a351871.R1.H2.R1.lean#L638-L868)
4. Qixin Miao (`Miao-Leon-QX`), supplementary derivation and original Lean attachment. [Public comment](https://github.com/lefttosolve2/open-math-agents/pull/216707#issuecomment-7605357170)
