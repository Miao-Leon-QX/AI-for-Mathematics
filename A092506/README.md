# Fixed Gaps in the Adjacent Totient Equation of OEIS A092506

**Qixin Miao** · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) · Version 1.0.0

This software release formalizes a generalization of Benoit Cloitre’s adjacent totient equation. For integers x ≥ 2, define D(x) = ⌊(3x − 2)/2⌋ − φ(x) − φ(x − 1). The [technical note](docs/A092506_Technical_Note.pdf) derives a two-argument classification from a bound on composite integers. A [Markdown edition](docs/A092506_Proof_Notes.md) provides further mathematical details.

## Results

- D(x) = 0 holds precisely for primes of the form 2ʲ + 1 with j ≥ 0.
- D(x) = 1 holds precisely for primes 2p + 1 with p an odd prime, and for powers of two whose predecessor is prime.
- The unique odd solution at gap three is 19. For even inputs there are other solutions, including 12.
- If d > 1 and neither d nor d − 1 is a power of two, every solution at gap d satisfies x ≤ 2d² + 1.
- The two solutions at gap six are 26 and 37. The [finite table](evidence/gap-six.csv) lists every input from 2 through 73. Lean also handles the additional endpoint 1 in the project statement.

## Reproduction

Run commands in the extracted directory containing this file. Python 3.10 or later is sufficient for the first two checks. Both work offline and use only the standard library.

1. Run `python3 check_release.py` to check the file hashes, validate the archived verification reports and recompute the gap-six table by direct coprimality counts.
2. Run `python3 examples.py` to repeat the independent sieve over 2 through 1,000,000. Compare the JSON with `evidence/examples.json`. Use `python3 examples.py --limit 10000` for a shorter test. Neither Python check runs Lean.
3. Run `python3 verify_lean.py` to replay the proof and both axiom audits. The first run requires network access and several gigabytes of storage for the pinned Lean and Mathlib environment. Use macOS or Linux with Git, GNU Bash, GNU timeout, Python 3.10+ and [elan](https://lean-lang.org/install/). Ensure that `lake` and `lean` are on PATH. The toolchain is Lean 4.33.1. Use a dedicated work directory for this release. The optional flag `--work-dir PATH` changes the default `.lean-check` directory.

On macOS with Homebrew, prepare GNU Bash and timeout in the same terminal session.

```bash
brew install bash coreutils
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
elan toolchain install leanprover/lean4:v4.33.1
python3 verify_lean.py
```

The verifier checks pinned repository and package revisions, then calls the [project checker](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/tools/check.sh) on the proof file. It next compiles the proof with 13 axiom queries and separately appends `audit/SignedGap.lean.inc` to the unmodified proof, separated by a single LF byte, for 9 further queries. This supplement is a source fragment for the verifier. The proof imports a project-specific module, so a stock Lean installation alone cannot resolve the imports.

The verifier prints the new evidence directory. Compare the target, verdict, hashes, and lists of axioms with the archived files. Runtimes and the generated audit identifier vary. The original target is `OMA.S_oeis_a092506.main`. The checker tests `OMA.solution` against its exact type. The direct audits cover the fixed-gap extensions and the equivalent integer formulation.

## Files and evidence

| Path | Purpose |
|---|---|
| `proofs/oeis-a092506.lean` | Exact GitHub attachment bytes under a Lean filename. |
| `audit/SignedGap.lean.inc` | Signed integer definitions, equivalence, identities and corollaries. |
| `evidence/official-verdict.json` | Raw output from the local project checker for the original statement. |
| `evidence/verification.json` | Versions, commit hashes, target, exit codes and both axiom audits. |
| `evidence/axiom-audit.txt`, `evidence/signed-audit.txt` | The two direct Lean outputs. |
| `evidence/checker-output.txt` | Checker timing record. |
| `evidence/provenance.json` | Public comment, attachment URL, publication timestamp and source checksum. |
| `evidence/examples.json`, `evidence/gap-six.csv` | Sieve results and exhaustive finite table. |
| `docs/` | Technical note, editable Typst source, proof notes and deposit metadata. |
| `CITATION.cff`, `SHA256SUMS` | Citation information and SHA-256 digests for all other files. |

To typeset the optional PDF source, use Typst 0.15.2 with Libertinus Serif, Lato and DejaVu Sans Mono. Run `typst compile docs/A092506_Technical_Note.typ note.pdf`. The proof and numerical checks do not depend on the typesetting software.

## Attribution and scope

The [original record](https://lefttosolve.com/p/oeis-a092506) credits Genbox for the equality case. The [public comment by Miao-Leon-QX](https://github.com/lefttosolve2/open-math-agents/pull/7834#issuecomment-7655245235) presents the fixed-gap extension. The archived proof was retrieved from the [public attachment](https://github.com/user-attachments/files/36263687/A092506_Lean_Proof.txt) and matched against the previously verified source. All checker results here are local. The comment does not confer platform credit for the extension.

OpenAI Codex assisted with the derivation, formalization, software, verification and documentation. Cite this release using its Zenodo record and the supplied citation metadata.
