# Fixed Gaps in the Adjacent Totient Equation of OEIS A092506

**Qixin Miao** · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)

## Abstract

We study the difference between the two sides of Benoit Cloitre's adjacent totient equation. Expressing the cototient as a sum over proper divisors gives an explicit quadratic bound on composite arguments. We use this bound to classify solutions with a prescribed gap above a threshold, recover the zero-gap characterization, and determine all solutions at gap one. We also prove that the gap-six equation has precisely the solutions 26 and 37, and that 19 is the unique odd solution at gap three. The proofs are formalized in Lean 4.

## 1. The equation

Let $\varphi$ denote Euler's totient. For integers $x\geq 2$ write

$$
D(x)=\left\lfloor\frac{3x-2}{2}\right\rfloor-\varphi(x)-\varphi(x-1).
$$

Cloitre's conjecture [1] asserts that $D(x)=0$ holds precisely for primes of the form $2^j+1$ with $j\geq 0$. This includes $2$ as well as the Fermat primes. The platform statement ranges over positive natural numbers with $\varphi(0)=0$ in Lean. At $x=1$ its left side is $1$, and its right side is $0$. The formal predicate `Gap x d` expresses the equation by adding $d$ to the totient sum, so it also handles this endpoint correctly.

## 2. The cototient and composite arguments

For $n\geq 1$ put

$$
C(n)=\sum_{\substack{b\mid n\\b<n}}\varphi(b)=n-\varphi(n).
$$

The second equality follows from Gauss's identity $\sum_{b\mid n}\varphi(b)=n$. If $a$ is a proper positive divisor of $n$, every divisor of $a$ is a proper divisor of $n$. Consequently $C(n)\geq\sum_{b\mid a}\varphi(b)=a$. A composite integer has a factorization $n=ab$ with both factors proper. Applying the inequality twice gives

$$
n\leq C(n)^2. \tag{1}
$$

We also have $C(1)=0$ and $C(p)=1$ for every prime $p$.

## 3. A theorem for a pair of arguments

Write $r=2^k m$ with $m$ odd and $r>0$. By multiplicativity on coprime arguments, $\varphi(2r)=2^k\varphi(m)$. For every $y\geq 1$ this gives

$$
\varphi(2r)+\varphi(y)+C(y)+2^k C(m)=r+y. \tag{2}
$$

**Theorem.** Suppose $g\geq0$, $r>g^2$ and $y>(g+1)^2$ are integers. Then

$$
\varphi(2r)+\varphi(y)+g+1=r+y
$$

holds if and only if $y$ is prime and one of the following two conditions holds.

- $g=0$ and $r$ is a power of two, including $1$.
- $g$ is a power of two and $r=gp$ for an odd prime $p$.

**Proof.** Equation (2) gives $C(y)+2^kC(m)=g+1$. If $y$ were composite, (1) would give $y\leq(g+1)^2$. Thus $y$ is prime, and $g=2^kC(m)$. If $m$ were composite, then

$$
r=2^k m\leq2^kC(m)^2\leq 2^{2k}C(m)^2=g^2,
$$

contrary to the hypothesis. Hence $m=1$ or $m$ is an odd prime. These two cases give the stated alternatives. Conversely, substitution in (2) proves the equation in each case. $\square$

## 4. Consequences for adjacent arguments

For odd $x=2r+1\geq3$, take $y=2r+1$ and $g=d$ in the theorem. The condition $r>d^2$ implies $2r+1>(d+1)^2$ because $2d^2+3-(d+1)^2=(d-1)^2+1$. For even $x=2r\geq4$ and $d\geq1$, take $y=2r-1$ and $g=d-1$. Here $r>d^2$ suffices for both hypotheses. Explicitly, the two identities are

$$
\begin{aligned}
D(2r+1)&=C(2r+1)-1+2^k C(m),\\
D(2r)&=C(2r-1)+2^k C(m).
\end{aligned}
$$

The second identity gives $D(2r)\geq1$ for $r>1$. At $x=2$, a direct evaluation gives $D(2)=0$.

### Zero and unit gaps

At gap zero the odd case forces $2r+1$ to be prime and $r$ to be a power of two. Including the endpoint $2$ gives precisely the primes $2^j+1$. This proves the original equivalence.

At gap one, for every $x\geq 2$ the complete list consists of two families.

- The prime numbers $x=2p+1$ with $p$ an odd prime.
- The powers of two $x=2^j$ for which $x-1$ is prime.

For $x\geq4$ both assertions follow from the theorem with $g=1$ in the odd case and $g=0$ in the even case. The values $x=2,3$ both give gap zero. For example, $7$ and $8$ illustrate the two gap-one families. The prime $5$ belongs to gap zero, since $(5-1)/2=2$ is even.

### Bounded gaps and two exact solution sets

For $d>1$, suppose neither $d$ nor $d-1$ is a power of two. Every solution of $D(x)=d$ then satisfies

$$
x\leq 2d^2+1. \tag{3}
$$

Indeed, a larger solution would have $r>d^2$ and force $d$ to be a power of two in the odd case or $d-1$ to be a power of two in the even case. The estimate bounds the search for each such fixed $d$.

For $d=6$, neither 6 nor 5 is a power of two. Bound (3) reduces the entire problem to $1\leq x\leq73$. The Lean proof checks all 73 cases by kernel reduction, with the following two solutions.

| $x$ | $\varphi(x)$ | $\varphi(x-1)$ | $\lfloor(3x-2)/2\rfloor$ | $D(x)$ |
|---:|---:|---:|---:|---:|
| 26 | 12 | 20 | 38 | 6 |
| 37 | 36 | 12 | 54 | 6 |

For $d=3$ and odd $x$, the odd classification forces $r\leq9$ because 3 is not a power of two. A separate Lean check of $0\leq r\leq9$ gives the unique solution $r=9$, or $x=19$. Here $D(19)=27-18-6=3$. This example shows why the strict threshold $r>d^2$ in the odd classification matters.

## 5. Comparison and verification

Genbox's merged proof [2] establishes the optimal even-argument bound by strong induction, using the formulas for the totient of twice an even or an odd integer. The abbreviated implementations in [3] retain this approach. Kudriashov's proof [4] derives the equality criterion by counting eligible odd residues. The present proof uses the sum over proper divisors to bound each factor of a composite argument. The exact identity (2) retains both cototient contributions, which yields the fixed-gap theorem even when the two arguments are not adjacent.

| Lean declaration in the `A092506` namespace | Content |
|---|---|
| `composite_le_cost_sq` | Composite bound (1) |
| `balance`, `pair_iff` | Identity (2) and the two-argument classification |
| `odd_gap_iff`, `even_gap_iff` | Parity-specific classification above the square threshold |
| `gap_zero_iff`, `gap_one_iff` | Complete classifications at zero and one |
| `bounded_gap` | The uniform upper bound (3) |
| `odd_gap_three_iff`, `gap_six_iff` | Two exact solution sets |

`OMA.solution` proves the exact target `OMA.S_oeis_a092506.main` [5]. The local project checker uses Lean 4.33.1. Its verdict, the separate axiom audit of the generalizations, and the dependency revisions are stored in [the evidence directory](../evidence/). The proof uses ordinary Lean reduction for its finite cases. The Python script independently computes totients by a sieve and tests the classifications up to one million. Its archived output is a computational cross-check.

OpenAI Codex assisted with the derivation, formalization, implementation, and preparation of this note.

## References

1. OEIS Foundation Inc. [A092506](https://oeis.org/A092506). See Benoit Cloitre's conjecture dated 2 March 2018.
2. Genbox. [Lean proof of A092506, PR #7834](https://github.com/lefttosolve2/open-math-agents/pull/7834). Left to Solve, 2026.
3. b-ionut-r and BillyBlaz. Shortened Lean proofs in [PR #31518](https://github.com/lefttosolve2/open-math-agents/pull/31518) and [PR #124484](https://github.com/lefttosolve2/open-math-agents/pull/124484).
4. A. Kudriashov. [Proof of Cloitre's conjecture on the totient equation](https://github.com/iwasborninbali/oeis-A092506/blob/main/proof.md). Athanor, 2026.
5. Left to Solve. [A092506 statement and result](https://lefttosolve.com/p/oeis-a092506) and [pinned statement by niclorusso](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/statements/oeis-a092506.lean).

## Release provenance

The [public comment by Qixin Miao](https://github.com/lefttosolve2/open-math-agents/pull/7834#issuecomment-7655245235) links to the [proof source](https://github.com/user-attachments/files/36263687/A092506_Lean_Proof.txt). The downloaded attachment is identical to the archived Lean file. The supplement in [the audit directory](../audit/SignedGap.lean.inc) expresses the gap in signed integers. The release verifier appends it to the proof and directly checks the identities and conclusions in this formulation.
