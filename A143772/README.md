# The Range of Complementary Divisor-Sum GCDs at a Prescribed Number of Distinct Prime Factors

Qixin Miao · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) · Version 1.0.0

For a positive integer m define G(m) as the gcd of d + m/d over all positive divisors d. The [proof note](A143772_Proof_Notes.md) gives the complete argument, an exact range classification for each number of distinct prime factors, and a comparison with the earlier proofs of [A143772](https://oeis.org/A143772).

For one distinct prime factor the possible values on composites are 1, 2, and p + 1 for every prime p. For any fixed number of distinct prime factors at least two, all positive even values and the two odd values 1 and 3 occur. Every admissible value occurs above every bound. The proof uses G(mq²) = gcd(G(m), q² − 1) for every prime q, including primes dividing m.

## Run the examples

Use Python 3.10 or newer from the extracted directory. The numerical examples require no third-party packages.

```bash
python3 examples.py
python3 examples.py --witness 10 3 --bound 100
python3 examples.py --witness 1 2 --bound 1000
```

The default survey enumerates complementary divisor sums for all inputs through 100,000, then tests the range conditions, the prime-square identity and the power laws. It verifies 58 constructive examples separately. The archived output is in [examples.json](evidence/examples.json). For a smaller survey use `python3 examples.py --limit 1000`.

The witness arguments are a desired gcd and a count of distinct primes. The optional lower bound is strict. For target 10 and count 3 with bound 100, the script returns 837947887549 and its factorization. It recomputes the gcd from all 18 divisors. Infeasible requests such as target 10 with count 1 are rejected by the classification. The constructor uses trial division to find primes and enumerates all divisors of the result. Use modest targets, counts and bounds. In the extension step the implementation seeks a prime larger than all existing prime factors and the requested bound. This suffices for freshness. The Lean proof uses the stronger condition that the prime exceed the entire previous integer.

## Replay the formal verification

Use Linux or macOS with Git, Python 3.10+, GNU Bash, GNU timeout, and the [Lean toolchain manager elan](https://lean-lang.org/install/). Put `lean` and `lake` on PATH. The first run requires network access and several gigabytes of free space for Lean and Mathlib. On macOS with Homebrew, prepare the shell with

```bash
brew install bash coreutils
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
```

Then run

```bash
elan toolchain install leanprover/lean4:v4.33.1
python3 verify_lean.py
```

The verifier creates a dedicated `.lean-check` directory by default. A different dedicated directory may be selected via `--work-dir PATH`. The verifier fetches pinned revisions of the checker and formal-conjectures projects and verifies the statement hash and Mathlib revision. It invokes the project checker and performs a separate Lean compilation with warnings treated as errors, implicit variables disabled and 16 axiom queries. A standalone Lean playground will lack the required project module `OMAStatements.S_oeis_a143772`.

A successful run prints the evidence directory. Compare the target, verdict, hashes and dependencies with the archived files. The run identifier and timings vary. Project acceptance in this release refers to local execution against the original target. The strengthened theorems are verified directly in Lean.

| Path | Content |
|---|---|
| `proofs/oeis-a143772.lean` | Complete proof, including the general results |
| `evidence/official-verdict.json` | Local verdict for the original target |
| `evidence/verification.json` | Exact revisions, SHA-256 hashes and direct axiom reports |
| `evidence/axiom-audit.txt` | Direct compiler output |
| `evidence/checker-output.txt` | Checker timings |
| `CITATION.cff` | Citation information |
| `SHA256SUMS` | SHA-256 digests for every other file |

Verify the extracted files with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The separately distributed `.lean.txt` attachment has exactly the same bytes as the proof under `proofs/`.

OpenAI Codex assisted with the mathematical derivation, Lean formalization, programming, verification and preparation of the documentation.

## Technical note and citation

The [technical note](docs/A143772_Technical_Note.pdf) summarizes the classification, the construction and the verification. The [deposit metadata](docs/A143772_Zenodo_Metadata.md) provide the proposed record description. Citation information is available in `CITATION.cff`. The pull requests referenced in the mathematical note document earlier work.
