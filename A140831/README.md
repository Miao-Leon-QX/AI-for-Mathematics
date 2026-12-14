# Prime-Power Inversions at Finitely Many Prescribed Offsets in OEIS A140831

Qixin Miao · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)  
Version 1.0.0

For every finite set of offsets, the proof constructs an arithmetic progression whose positive starting points realize a prime-power inversion at every specified position. Consecutive offset sets give runs of arbitrary length. The original adjacent-pair conjecture is the length-two case.

The mathematical proof, comparison with the recorded progression, and worked examples are in [the technical note](docs/A140831_Technical_Note.pdf). The proof source matches the attachment to the [public GitHub comment](https://github.com/lefttosolve2/open-math-agents/pull/7962#issuecomment-7627424765).

## Run the numerical examples

Use Python 3.10 or later. The examples use only the Python standard library. Run these commands from the extracted archive directory.

```bash
python3 examples.py
python3 examples.py 0 4 7 --bound 1000000000
```

Each command reports a residue, a modulus, a start above the stated lower bound, and the maximal powers of the prime divisors used to certify each inversion. The first start is 24,636,324 with offsets 0, 1, and 2. The second is 1,598,657,196 with offsets 0, 4, and 7. Pass any finite list of nonnegative offsets and optionally a nonnegative `--bound`.

## Rerun the Lean verification

Install Python 3.10 or later, Git, GNU Bash, GNU `timeout`, and the Lean toolchain manager `elan`. The first run retrieves the pinned upstream checkouts, Lean 4.33.1, and the Mathlib cache. [Lean installation](https://lean-lang.org/install/) · [Pinned project verification procedure](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/VERIFY.md)

On macOS with Homebrew, the following commands put GNU Bash and GNU `timeout` on the current terminal's PATH after the Lean tools have been installed.

```bash
brew install bash coreutils
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
```

From the extracted archive directory, run

```bash
python3 verify_lean.py
```

The verifier passes `proofs/oeis-a140831.lean` to the project checker, which tests the exact Lean target `OMA.S_oeis_a140831.main`. It then runs a direct Lean check with the supplemental audit appended to a temporary copy. Both checks must succeed for the command to complete. The command prints the path to a new `.lean-check/result-*/` directory containing the verdict, axiom reports, and pinned environment details. Use `--work-dir PATH` to select a different cache and output location.

Verify the distributed files with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

## Archive contents

| File | Content |
| --- | --- |
| `proofs/oeis-a140831.lean` | General finite-offset theorem, consecutive runs, and a formal proof of the original target. |
| `proofs/audit_a140831.lean` | Supplemental audit appended by the verifier, including both examples. |
| `examples.py` | Exact-integer construction and certificate computation. |
| `verify_lean.py` | Pinned project checker and direct Lean audit. |
| `docs/A140831_Technical_Note.pdf` | Mathematical statement, proof, comparison, and references. |
| `docs/A140831_Technical_Note.md` | Editable text of the technical note. |
| `docs/A140831_Zenodo_Metadata.md` | Deposit title, description, and bibliographic fields. |
| `evidence/` | Checker verdict, axiom audit, example outputs, and source provenance. |
| `CITATION.cff` | Citation metadata for version 1.0.0. |

## Attribution

The OEIS entry records the original conjecture by Mike Jones. Denyven's merged solution supplies a fixed progression for the two-term case. This distribution formalizes a general construction for arbitrary finite offset sets. OpenAI Codex assisted with the derivation, formalization, implementation, and archive preparation. [OEIS A140831](https://oeis.org/A140831) · [Denyven's proof](https://github.com/lefttosolve2/open-math-agents/pull/7962)
