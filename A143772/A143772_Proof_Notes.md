# The Range of Complementary Divisor-Sum GCDs at a Prescribed Number of Distinct Prime Factors

**Qixin Miao** · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)  
AI for Math · OEIS A143772 · Version 1.0.0

## Abstract

For a positive integer $m$, let $G(m)$ be the greatest common divisor of $d+m/d$ over all positive divisors $d$ of $m$. We determine the range of $G$ on composite integers with exactly $s$ distinct prime factors, for each $s\ge1$. For $s=1$ the range consists of $1$, $2$, and $p+1$ for primes $p$. For every $s\ge2$ it consists of the positive even integers together with $1$ and $3$. In each case every admissible value occurs above every bound. The argument uses a prime-square identity that also holds for primes already dividing the input. A construction with two arithmetic progressions gives composite witnesses of the form $pq^2$ for each positive even target. Lean 4 verifies the classification, the power identities, and the original range statement.

## 1. Problem and main result

Write
$$
G(m)=\gcd_{d\mid m}\left(d+\frac{m}{d}\right),\qquad
\omega(m)=\#\{p:p\ \text{prime},\ p\mid m\}.
$$

OEIS A143771 gives $G$ on all positive integers. OEIS A143772 evaluates it at the successive composite integers [1,2]. Thus $m$ denotes the number being factored, not its index in the list of composites. Robert G. Wilson v proposed the unrestricted range in 2008. The Left to Solve record describes that range as a known result and credits Solfanbtc for the Lean proof [3].

**Theorem 1.** Let $s\ge1$ and $B\ge0$ be integers. The possible values of $G(m)$ for composite $m>B$ with $\omega(m)=s$ form the following set.

| Number of distinct prime factors | Exact range |
|---|---|
| $s=1$ | $\{1,2\}\cup\{p+1:p\ \text{prime}\}$ |
| Every fixed $s\ge2$ | $\{1,3\}\cup\{2,4,6,8,\ldots\}$ |

The bound $B$ is arbitrary. Each admissible value therefore occurs infinitely often even after $s$ has been fixed. The result for $s\ge2$ includes exactly two prime factors *without* requiring the integer to be squarefree.

## 2. A divisor criterion and a square identity

For $g,m\ge1$ the following equivalence holds.
$$
g\mid G(m)\quad\Longleftrightarrow\quad
g\mid m+1\quad\text{and}\quad d^2\equiv1\pmod g
\quad\text{for every }d\mid m. \tag{1}
$$

For necessity use $d=1$, then subtract $m+1$ from $d(d+m/d)$. For sufficiency put $e=m/d$ and use the exact integer identity
$$
d+e=d(m+1)-e(d^2-1).
$$
No modular inverse is required.

Let $S_g(n)$ mean that every divisor of $n$ has square congruent to $1$ modulo $g$. Then $S_g(ab)$ is equivalent to $S_g(a)\land S_g(b)$. Indeed, each divisor of $ab$ splits as a product of a divisor of $a$ and a divisor of $b$, even when $a,b$ have common factors. Because $S_g(n)$ implies $n^2\equiv1\pmod g$, (1) gives
$$
g\mid G(mn^2)\quad\Longleftrightarrow\quad g\mid G(m)\ \text{and}\ S_g(n). \tag{2}
$$

For $n=q$ prime, $S_g(q)$ is equivalent to $g\mid q^2-1$. Equality of the sets of common divisors now proves the central identity
$$
\boxed{G(mq^2)=\gcd(G(m),q^2-1)}. \tag{3}
$$
Here $m\ge1$ is arbitrary. In particular, (3) applies when $q\mid m$.

## 3. Powers and the one-prime case

For $m\ge1$ we have
$$
G(m^{2j+1})=G(m)\quad(j\ge0),\qquad
G(m^{2j})=\gcd(m+1,2)\quad(j\ge1). \tag{4}
$$
For the first formula, (1) gives $S_{G(m)}(m)$. Applying (2) with $n=m$ repeatedly preserves the value. For the second, take the base argument in (2) to be $1$, for which $G(1)=2$. A factor of $2$ survives exactly when every divisor of $m^j$ is odd, equivalently when $m$ is odd.

An integer with exactly one distinct prime divisor has the form $p^k$. Since $G(p)=p+1$, formula (4) proves the necessity of the first row of Theorem 1. The witnesses $4$, $9$, and $p^3$ give $1$, $2$, and $p+1$, respectively. Taking sufficiently large odd powers preserves both the value and the number of distinct prime factors.

## 4. Constructing every even target

Let $g$ be positive and even. For a prime $p$, (3) reads
$$
G(pq^2)=\gcd(p+1,q^2-1).
$$
We prescribe the first prime so that a single residue for the second gives precisely $g$.

Put $A=g(2g+3)-1$ and $L=g(g+1)(g+2)$. The residues of $A$ modulo $g$, $g+1$, and $g+2$ are respectively $-1$, $-2$, and $1$. Since $g+1$ is odd, $\gcd(A,L)=1$. By Dirichlet’s theorem choose a prime $p>B$ with $p\equiv A\pmod L$. Then
$$
p+1\equiv g\pmod{g+1},\qquad
\gcd(p+1,g(g+2))=g\gcd(2g+3,g+2)=g.
$$
The first congruence makes $g+1$ coprime to $p+1$. A second application of Dirichlet’s theorem gives a prime $q>p$ with $q\equiv g+1\pmod{p+1}$. It follows that
$$
q^2-1\equiv g(g+2)\pmod{p+1},\qquad
G(pq^2)=g.
$$
Both primes may be taken above any prescribed bound. The construction uses a polynomial residue for $p$ and a single progression for $q$.

## 5. Extending to every fixed number of prime factors

For odd $m$, each pair of complementary divisors consists of two odd integers. Consequently $G(m)$ is even. For even $m$, the divisor $2$ in (1) gives $G(m)\mid3$. This proves the unrestricted upper inclusion.

Suppose $G(m)=g$ and $m>1$. Choose a prime $t>\max(m,B)$ with $t\equiv1\pmod g$. It is a new prime factor. Formula (3) gives
$$
G(mt^2)=g,\qquad\omega(mt^2)=\omega(m)+1.
$$
The construction in Section 4 supplies the initial two-prime cases for positive even targets. Start with $4$ and $8$ for the targets $1$ and $3$, then apply the extension once to obtain two prime factors. Induction now proves the second row of Theorem 1. The original A143772 range follows by taking $s=2$ and $B=0$ for the existence direction.

## 6. Worked example

The value $10$ cannot occur at a prime power since $10-1=9$ is composite. For two distinct prime factors one can use $m=109\cdot 11^2=13189$. The three unordered divisor pairs have sums $13190$, $1210$, and $230$, whose gcd is $10$. Equivalently, $\gcd(110,120)=10$. Since $19^2-1=360$, multiplying by $19^2$ gives $4761229$, a three-prime example with the same value. These small witnesses illustrate (3) and need not follow the sufficient residue choices of Section 4.

The executable constructor follows Section 4. With $g=10$ it may take $p=229$ and $q=241$. For three factors it then takes $t=251$. A direct enumeration of the 18 positive divisors of $229\cdot241^2\cdot251^2=837947887549$ gives gcd $10$.

## 7. Comparison and formal verification

The merged proof in PR 8248 constructs a semiprime $pq$ using Dirichlet’s theorem and congruences at prime powers dividing $p^2-1$. It reduces the target to $\gcd(p+q,p^2-1)$ [4]. PR 8345 also uses semiprimes, with explicit residue choices [5]. Both the present construction and those proofs use primes in arithmetic progressions. Here the variable $q$ enters through a square. The resulting identity (3) is valid for every positive base $m$ and allows the number of prime factors to be changed while the value is preserved. The contribution claimed here is the derivation and formalization of this refinement relative to the cited proofs. No claim of historical priority is made.

| Lean declaration in namespace `A143772` | Mathematical content |
|---|---|
| `criterion`, `squares_mul` | The divisor criterion and its multiplicative condition |
| `square_test`, `squares_prime`, `prime_square_update` | Equations (2) and (3) |
| `prime_value`, `odd_power`, `even_power` | Evaluation at primes and powers |
| `range_bound` | Restriction on the possible odd values |
| `seed_prime`, `even_seed` | Construction of $pq^2$ for every positive even target |
| `extend`, `prescribed` | Extension and classification at every $s=r+2$ |
| `one_factor`, `one_factor_beyond` | Classification at $s=1$ and arbitrary lower bounds |

The pinned project checker accepted `OMA.solution` locally as a proof of `OMA.S_oeis_a143772.main`. A direct Lean 4.33.1 run audited the 15 named declarations above and `OMA.solution`. All dependencies lie within `propext`, `Classical.choice` and `Quot.sound`. The formal statement is imported from the project [6]. The proof does not invoke the target as a premise.

A separate Python program enumerates divisor pairs up to 100,000, covering 90,407 composites. It checks 45,151 prime-square updates, including 17,466 with $q\mid m$, and 407 power identities. It constructs 58 witnesses and verifies each by summing complementary divisors directly and taking their gcd. All checks passed. These finite checks supplement the formal proof.

OpenAI Codex assisted with the derivation, Lean formalization, software and documentation.

## References

1. OEIS Foundation Inc. [A143771](https://oeis.org/A143771). Greatest common divisor of complementary divisor sums.
2. OEIS Foundation Inc. [A143772](https://oeis.org/A143772). See the comment of Robert G. Wilson v, 8 September 2008.
3. Left to Solve. [A143772, problem statement and attribution](https://lefttosolve.com/p/oeis-a143772).
4. Solfanbtc. [PR 8248](https://github.com/lefttosolve2/open-math-agents/pull/8248), merged proof, and [pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/proofs/oeis-a143772.lean).
5. caa1982. [PR 8345](https://github.com/lefttosolve2/open-math-agents/pull/8345), alternative submission.
6. Sai-yr. [PR 7427](https://github.com/lefttosolve2/open-math-agents/pull/7427) and [pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/statements/oeis-a143772.lean).
