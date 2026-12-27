# Finite Hamming spectra and sharp phase recovery in the regular paperfolding word

**Qixin Miao** · [ORCID](https://orcid.org/0009-0003-8664-632X) · [OEIS A014577](https://oeis.org/A014577) · [Public discussion](https://github.com/lefttosolve2/open-math-agents/pull/42641#issuecomment-8122366782)

This project determines the attainable Hamming distances between finite factors of the regular paperfolding word and derives the sharp substitution threshold for recovering the starting phase. The [public comment](https://github.com/lefttosolve2/open-math-agents/pull/42641#issuecomment-8122366782) reports these results alongside the discussion of the dragon-direction recurrence in [Open Math Agents PR 42641](https://github.com/lefttosolve2/open-math-agents/pull/42641). The two questions concern the same sequence. This directory contains the independent [Lean development](proofs/Paperfolding.lean), [examples](examples.py) and [verification log](evidence/lean.txt).

## 1. A finite distance problem

Use zero-based indexing. The binary word $a$ satisfies
$$
a(4j)=1,\qquad a(4j+2)=0,\qquad a(2j+1)=a(j).
$$
For a factor of length $N$ starting at $x$, let $H_N(x)$ denote its number of ones. Define $W(N)=\max_x H_N(x)-\min_x H_N(x)$. The distance $D_N(x,y)$ counts the positions where the two length-$N$ factors disagree. The phase of a start $x$ is its residue modulo $2^k$. Its pairwise depth with $y$ is the largest integer $r\leq k$ with $x\equiv y\pmod{2^r}$. Starts in the same phase have depth $k$.

Let $k\geq3$, $m\geq1$, $N=2^{k+2}m$ and $w=W(2m)$. For each $0\leq r<k$, the distances at depth $r$ form an entire interval of integers
$$
[c_r-w,c_r+w],\qquad c_0=2^{k+1}m,\qquad c_r=12m\,2^{k-r-1}\quad(1\le r<k).
$$
Both starts vary. Fixing the displacement in advance would impose an additional restriction. The result at depth $k$ used here is the bound $D_N(x,y)\leq8m$. The minimum distance between distinct phases is exactly $12m-w$.

## 2. Proof structure

In a factor of length $4t$, the even positions contribute exactly $t$ ones. The odd positions give a half-length factor, so $H_{4t}(x)=t+H_{2t}(\lfloor x/2\rfloor)$ and $W(4t)=W(2t)$. Sliding a factor by one changes the weight by at most one. Every integer between the extreme weights therefore occurs, and their differences fill the entire interval from $-W$ to $W$.

For opposite parities, a decomposition into blocks of eight yields, for example,
$$
D_{8t}(4u,4v+1)=4t+H_{2t}(v)-H_{2t}(u).
$$
The other three residue pairs give the same two weights with a possible reversal of sign. The displayed pair already realizes every integer in the interval. For starts of equal parity the odd positions contribute a shorter distance and the even positions contribute either zero or the entire half-length,
$$
D_{2t}(x,y)=D_t(\lfloor x/2\rfloor,\lfloor y/2\rfloor)
+t\,\mathbf 1_{x\not\equiv y\bmod 4}.
$$
Iterating this identity gives the other centers. Doubling both starting indices supplies the converse direction in the induction. The width remains constant through these scalings.

## 3. Decoding, collision and noise

The width satisfies $w\leq2m$, with $w+2\leq2m$ for $m\geq2$. Comparing the intervals and the same-phase bound yields a unique depth from the distance except at $(k,m,D)=(3,1,14)$. For length 32 the pairs $(3,80)$ and $(4,80)$ have respective depths 0 and 2 but distance 14 in both cases. The phase itself is not inferred from a distance alone.

Consider an observed binary block with at most $e$ substitutions. Its starting phase is uniquely determined for every admissible observation exactly when
$$
2e+w<12m.
$$
Indeed two Hamming balls of radii $e,f$ intersect exactly when the distance between their centers is at most $e+f$. The converse follows by assigning disagreements to the two error budgets. The minimum cross-phase distance above is attained. When $m=2^t$, scaling gives $w=2$, so the maximal correctable radius is $6\cdot2^t-2$.

For $k=3$ and $m=1$ four substitutions are always correctable. The starts 12 and 80 have different residues modulo 8 and distance 10. The word below lies at distance five from both, showing why five substitutions can destroy this guarantee.

    11011000110010001001110110011100

## 4. Formalization and numerical protocol

In the Lean source the parameter $s$ denotes $k-3$, and the function **size** denotes $32\cdot2^s m$. The predicate **Width** expresses both a global bound and its attainment.

| Lean declaration in namespace Paperfold | Mathematical content |
|---|---|
| width_exists, width_unique, width_scaled | Attained width and invariance under scaling |
| odd_spectrum, even_spectrum, finite_spectrum | Exact sets of distances over the distinct-phase layers |
| separation, attain, same_iff_small | Sharp separation and the same-phase criterion |
| decode_correct, collision_iff | Decoder and its sole ambiguous distance triple |
| intersect_iff, phase_threshold, dyadic_recovery | Exact noise threshold |
| phase_cover | Finite representatives for factors together with their phases |

For $N\leq2^b$, every length-$N$ block has a representative beginning below $6\cdot2^b$ with the same phase modulo $2^{b+1}$. The induction starts from representatives $0,2,1,5$ for the four parity and bit combinations. At each step the representative is doubled and the original low bit is restored. This controls the enumeration even when factors have several starting phases.

From this directory, use Lean 4.33.1 and Python 3.10 or later.

    python3 verify_lean.py
    python3 examples.py
    python3 examples.py --case 3 1

The Lean file imports only Std. The optional flag `--replay` invokes leanchecker in a fresh environment. The default numerical run compares 12 parameter choices and 7,237,920 unordered pairs of distinct starts. Self-pairs contribute zero in the final layer. The executable uses the odd part of $i+1$ modulo four to compute the bit. The Python implementation is separate from the Lean proof. For an optional prefix comparison, supply the [OEIS b-file](https://oeis.org/A014577/b014577.txt) with `--bfile b014577.txt`. The included enumeration log records a comparison of 10,001 terms.

## 5. Related work

[Self-matching bands in the paperfolding sequence](https://doi.org/10.2298/AADM101204031B) studies matching fractions under a fixed shift. [Madill and Rampersad](https://arxiv.org/abs/1208.2856) study abelian complexity, which in this binary setting counts the distinct weights. [Burns](https://arxiv.org/abs/2210.14719) studies the appearance function for paper-folding words. The present note formulates the finite, simultaneous distance sets by depth and uses their extrema to determine a noise threshold. No priority claim is made.

OpenAI Codex assisted with mathematical development, the reconstruction and verification.

