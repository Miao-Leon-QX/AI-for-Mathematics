# AI for Math: Lean-Verified Proofs and Python Explorations

**Qixin Miao**, version **0.1.0**. [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) · [GitHub Miao-Leon-QX](https://github.com/Miao-Leon-QX)

This collection presents AI-assisted mathematical derivations alongside executable Python code, Lean proofs, and their verification records. The first entry derives an odd upper bound for a single step of the gcd recurrence in OEIS A351871 and characterizes exactly when the next term exceeds the larger input. The derivation and its relation to the original conditional reduction are available as a [proof note](entries/a351871/A351871_Proof_Notes.pdf) with [editable Markdown source](entries/a351871/proof-notes.md). The [Zenodo deposit information](docs/Zenodo.md) supplies the record description and citation metadata.

## Run the Python examples

Extract the ZIP and open its root directory in a terminal. Python 3.10 or later suffices. The Python examples use only the standard library.

```bash
python3 -m ai_for_math list
python3 -m ai_for_math a351871 demo
python3 -m ai_for_math a351871 step 4 6
python3 -m ai_for_math a351871 scan --limit 100
python3 -m ai_for_math a351871 orbit 4 6 --steps 4
python3 -m unittest discover -s tests -v
```

The inputs `4 6` give `g=2`, `z=7`, and `exceeds_M=true`. Enumeration through 100 examines 4,950 distinct unordered pairs, of which 1,907 meet the bound's hypotheses. Exactly 49 overshoot the larger input. For coprime or equal positive inputs, the script reports the next term and evaluates the signed identity with `bound_applies` set to `false`. The `orbit` command detects repetitions of ordered pairs. It returns `null` for `cycle` if the requested step limit is reached before a repetition.

To install the command-line package, run `python3 -m pip install .` in a Python virtual environment and call `ai-for-math a351871 demo`. The proof sources, documents, and archived evidence are provided in the extracted project directory.

## Reproduce the Lean verification

Install Git, the Lean toolchain manager elan, Bash, and GNU `timeout`. The command below is for macOS with Homebrew. Linux users can install elan and GNU coreutils through their usual package sources. On Windows, run the verification in WSL. The initial toolchain and dependency downloads require Internet access. Allow approximately 15 GB of available space. [Lean installation](https://lean-lang.org/install/) · [Project checker documentation](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)

```bash
brew install elan-init git coreutils bash
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
```

Run `python3 scripts/verify_lean.py` from the archive root. The script builds and audits the Lean proofs using pinned revisions. It writes each run to a new `.aifm-work/results-*/` directory and prints its path. A complete run writes `standalone, original, bridge` to `completed.txt`.

| Check | Output | Expected result |
|---|---|---|
| Standalone proofs | `a351871-standalone-lean.txt` | The three named declarations use axioms from the permitted set. |
| Original project reduction | `official-verdict.json` | `accepted`, type `reduction`, target `OMA.R_oeis_a351871_R1.H2`. |
| Recurrence equivalence | `bridge-lean.txt` | The two definitions agree for all natural-number inputs. The proof has no axiom dependencies. |

Run `python3 scripts/verify_lean.py --local-only` to check just the standalone Lean module. The equivalent manual build and audit use the following commands.

```bash
cd lean
lake exe cache get Mathlib
lake build
lake env lean -DwarningAsError=true AuditA351871.lean
```

The archive includes the [raw verification records](entries/a351871/evidence/) and the [original Lean reduction](entries/a351871/original/oeis-a351871.R1.H2.R1.lean). The archived reduction and the publicly posted attachment contain identical bytes. [Public comment and attachment](https://github.com/lefttosolve2/open-math-agents/pull/216707#issuecomment-7605357170)

To verify the extracted files, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux from the archive root.

## Add an entry

Create a topic directory under `entries/` for the proof note, sources, and verification records. Add the Python module under `ai_for_math/` and register its commands in `__main__.py`. Add the Lean module under `lean/AIMath/`, import it from `lean/AIMath.lean`, and include a `#print axioms` audit for the declarations being archived. Register the entry identifier, module, audit file, and declaration names in [catalog.json](ai_for_math/catalog.json) so that the verification script can run the audit. An entry that uses an external checker can include its own verification step. For a new release, update the version, `CITATION.cff`, and the Zenodo description.
