# Zenodo deposit metadata

| Field | Entry |
| --- | --- |
| Resource type | Software |
| Title | The Range of Complementary Divisor-Sum GCDs at a Prescribed Number of Distinct Prime Factors |
| Creator | Qixin Miao |
| ORCID | [0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) |
| Language | English |
| Version | 1.0.0 |
| Keywords | OEIS A143772, OEIS A143771, complementary divisors, greatest common divisor, prime factors, Lean 4, Python |
| Files | `A143772_Zenodo_v1.0.0.zip` and the optional standalone note `A143772_Technical_Note.pdf` |

## Description

For a positive integer m, let G(m) be the greatest common divisor of d + m/d over the positive divisors d of m. This work refines the range problem in OEIS A143772 by fixing the number s of distinct prime divisors of the composite input. For s = 1 the exact range consists of 1, 2 and p + 1 for primes p. For every fixed s ≥ 2 the range consists of all positive even integers together with 1 and 3. Every admissible value occurs above every prescribed bound.

The proof establishes G(mq²) = gcd(G(m), q² − 1) for every prime q, including those already dividing m. Two arithmetic progressions yield witnesses of the form pq² for any positive even target. Multiplication by suitable prime squares then increases the number of distinct prime factors while preserving the value.

The archive contains Lean 4.33.1 proofs, a technical note, Python programs and local verification records. The project checker accepted the original range target. Separate Lean checks cover the fixed-factor classifications. Python enumeration covered 90,407 composite inputs through 100,000 and 45,151 prime-square updates. OpenAI Codex assisted with the derivation, formalization and software.

## Related works

Use the relation **References** with the URL scheme.

- <https://oeis.org/A143772>
- <https://lefttosolve.com/p/oeis-a143772>
- <https://github.com/lefttosolve2/open-math-agents/pull/8248>
- <https://github.com/lefttosolve2/open-math-agents/pull/8345>
- <https://oeis.org/A143771>

Confirm the release date and the applicable license before publication.
