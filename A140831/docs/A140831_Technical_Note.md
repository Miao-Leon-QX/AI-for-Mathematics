# Prime-Power Inversions at Finitely Many Prescribed Offsets in OEIS A140831

**Qixin Miao** · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)

### Abstract

We prove that, for every finite set of nonnegative offsets, one infinite arithmetic progression of starting points realizes a prime-power inversion at all prescribed positions. The proof selects a fresh pair of primes at each induction step and uses the Chinese remainder theorem to combine the resulting constraints. Consecutive offset sets give runs of arbitrary length beyond every lower bound. The two-term case recovers the conjecture recorded in OEIS A140831. We formalize the general theorem and its specializations in Lean 4 and provide an exact-arithmetic Python implementation.

## 1. Definition and main result

For a positive integer $u$ and a prime $p$, let $v_p(u)$ be the exponent of $p$ in the canonical prime factorization of $u$. A **prime-power inversion** of $u$ consists of two prime divisors $p<q$ for which

$$
p^{v_p(u)}>q^{v_q(u)}.
$$

The terms of OEIS A140831 are precisely the positive integers with such an inversion. The OEIS entry records Mike Jones's conjecture that infinitely many $n$ satisfy the condition at both $n$ and $n+1$ [1].

**Theorem.** For every finite set $S$ of nonnegative integers there are $M\geq 1$ and $a\geq 0$ such that every positive integer $n$ with $n\equiv a\pmod M$ has the following property. For every $i\in S$, the integer $n+i$ has a prime-power inversion.

**Corollary.** For any integers $L\geq 1$ and $B\geq 0$, there exists $n>B$ such that every integer in the interval from $n$ to $n+L-1$ has a prime-power inversion. More generally, any prescribed finite set of offsets can be realized beyond $B$.

Taking $S=\{0,1\}$ gives the original conjecture. Since all positive members of the constructed class are valid starts, the conclusion yields infinitely many realizations for each fixed $S$.

## 2. Proof of the finite-offset theorem

### An inversion certificate

Let $u>0$, let $p,q$ be primes with $p<q<p^2$, and suppose

$$
u\equiv 0\pmod {p^2},\qquad u\equiv q\pmod {q^2}.
$$

The first condition implies $v_p(u)\geq 2$. The second implies $q\mid u$ and $q^2\nmid u$, so $v_q(u)=1$. Therefore both primes divide $u$ and

$$
p^{v_p(u)}\geq p^2>q=q^{v_q(u)}.
$$

This condition gives an inversion regardless of the other prime factors of $u$.

### Extension by one offset

For the empty set, take $a=0$ and $M=1$. Suppose the class $a\bmod M$ realizes all offsets in a finite set $S$. Let $i$ be an offset to be added. Choose a prime $p>\max(M,2)$. Bertrand's postulate gives a prime $q$ with

$$
p<q\leq 2p<p^2.
$$

The primes $p$ and $q$ are distinct and exceed $M$, so $M,p^2,q^2$ are pairwise coprime. Impose the congruences

$$
n\equiv a\pmod M,\qquad n+i\equiv 0\pmod {p^2},\qquad n+i\equiv q\pmod {q^2}.
$$

The Chinese remainder theorem gives a residue class $b\bmod (Mp^2q^2)$ satisfying all three conditions. Its reduction modulo $M$ is the earlier class, so all offsets in $S$ retain their inversions. The last two conditions certify an inversion at $n+i$. Finite induction proves the theorem.

To realize an arbitrary $S$ beyond $B$, take $n=a+M(B+1)$ in the class produced by the theorem. This integer is positive and exceeds $B$. The consecutive-run corollary follows by taking $S=\{0,\ldots,L-1\}$.

## 3. Prior proofs and numerical examples

### Fixed progressions and the finite-offset construction

Denyven's merged proof assigns $(2,3)$ to $n$ and $(5,7)$ to $n+1$ in the progression $n=3324+44100t$, where $t$ is a nonnegative integer [2]. The later compression in PR #28928 uses the same progression [3]. Sai-yr's publicly linked proof uses the same two pairs in the progression $28524+44100t$ [4]. These constructions establish the adjacent-pair result.

The arguments share the local sufficient condition $p^2\mid u$ and $q\mid u$ with $q^2\nmid u$ and $p<q<p^2$. The finite-offset theorem applies that condition inductively, choosing a new pair for each offset and retaining the previously imposed residue class. This supplies a single class for arbitrary finite $S$, including sets with nonconsecutive offsets.

### Exact-arithmetic examples

The Python script selects disjoint pairs of small consecutive primes and combines their prime-square congruences using modular inverses. It then computes the maximal powers of the specified prime divisors by repeated exact division. For $S=\{0,1,2\}$ the script gives $n\equiv 24{,}636{,}324\pmod {901{,}800{,}900}$.

| Offset | Integer at the least positive start | Prime pair | Maximal prime powers |
|---:|---:|:---:|:---:|
| 0 | 24,636,324 | $(2,3)$ | $4>3$ |
| 1 | 24,636,325 | $(5,7)$ | $25>7$ |
| 2 | 24,636,326 | $(11,13)$ | $121>13$ |

For $S=\{0,4,7\}$ the same pairs give $n\equiv 696{,}856{,}296\pmod {901{,}800{,}900}$. The first member of this class above $10^9$ is $1{,}598{,}657{,}196$. The direct Lean audit certifies the three designated inversions in each example.

## 4. Formal verification and reproducibility

| Lean declaration | Statement verified |
| --- | --- |
| `A140831Patterns.congruence_pattern` | A residue class realizes every offset in a finite set. |
| `A140831Patterns.pattern_beyond` | Each finite set can be realized past any given bound. |
| `A140831Patterns.runs_beyond` | Runs of every length occur beyond every bound. |
| `OMA.solution` | Exact platform target `OMA.S_oeis_a140831.main`. |

A local run of the pinned project checker in Lean 4.33.1 returned `accepted` with type `proof` for the original target [5]. The exact-target guard succeeded. An additional Lean run checked the general theorems and the two concrete examples. The dependency audit listed only `propext`, `Classical.choice`, and `Quot.sound` for each audited declaration. The deposited proof agrees byte for byte with the Lean source attached to the public GitHub comment [6].

The archive records the dependency revisions, SHA-256 checksums, verdict, and axiom audit. See `README.md` for the commands to reproduce both computations and rerun the verification.

### Acknowledgment

OpenAI Codex assisted with the mathematical derivation, Lean formalization, Python implementation, and preparation of the archive.

### References

1. OEIS Foundation Inc. *The On-Line Encyclopedia of Integer Sequences*, A140831. The entry includes Mike Jones's conjecture of June 18, 2022. [OEIS entry](https://oeis.org/A140831)
2. Denyven. Lean proof of the adjacent-pair conjecture. [PR #7962](https://github.com/lefttosolve2/open-math-agents/pull/7962)
3. umarsxlim. Shortened Lean implementation of the recorded proof. [PR #28928](https://github.com/lefttosolve2/open-math-agents/pull/28928)
4. Sai-yr. Lean proof using the progression $28524+44100t$. [Lean source](https://github.com/Sai-yr/open-math-agents/blob/366a4308dc2c0e86ad60039a57e512345cf8e4b2/proofs/oeis-a140831.lean)
5. Left to Solve. [Problem and recorded solution](https://lefttosolve.com/p/oeis-a140831) and [pinned verification procedure](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/VERIFY.md).
6. Miao, Q. Finite-offset theorem and Lean source, posted as `Miao-Leon-QX`. [GitHub comment](https://github.com/lefttosolve2/open-math-agents/pull/7962#issuecomment-7627424765)
