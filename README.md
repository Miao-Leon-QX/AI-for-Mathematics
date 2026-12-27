# AI for Mathematics

**Qixin Miao** · [ORCID](https://orcid.org/0009-0003-8664-632X) · [GitHub profile](https://github.com/Miao-Leon-QX)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25689679.svg)](https://doi.org/10.5281/zenodo.25689679)

This repository collects Lean 4 formalizations of results in number theory and combinatorics on words. Each folder contains a mathematical note, proof sources, Python examples and local verification records.

## Projects

| OEIS | Contribution | Result | Files |
| --- | --- | --- | --- |
| [A351871](A351871/) | `Alternative Proof` | A sharp one-step bound for a gcd recurrence and its equality criterion | [Lean](A351871/lean/AIMath/A351871/OneStep.lean) · [Note](A351871/entries/a351871/A351871_Proof_Notes.pdf) |
| [A140831](A140831/) | `Generalization` | Prime-power inversions at any finite set of prescribed offsets | [Lean](A140831/proofs/oeis-a140831.lean) · [Note](A140831/docs/A140831_Technical_Note.pdf) |
| [A092506](A092506/) | `Generalization` | Fixed gaps in the adjacent totient equation and the exact solutions at gap six | [Lean](A092506/proofs/oeis-a092506.lean) · [Note](A092506/docs/A092506_Technical_Note.pdf) |
| [A143772](A143772/) | `Generalization` | A refined range classification for each prescribed number of distinct prime factors | [Lean](A143772/proofs/oeis-a143772.lean) · [Note](A143772/docs/A143772_Technical_Note.pdf) |
| [A005590](A005590/) | `Structural Characterization` | First occurrences of signed adjacent pairs and sharp reconstruction of their dyadic counts | [Lean](A005590/proofs/A005590Mathlib.lean) · [Note](A005590/docs/A005590_Technical_Note.pdf) |
| [A014577](A014577/) | `Structural Characterization` | Finite Hamming spectra and the sharp phase-recovery threshold for the regular paperfolding word | [Lean](A014577/proofs/Paperfolding.lean) · [Note](A014577/README.md) |

## Reproducing the results

Open a project folder and follow its README from that directory. The Python examples use the standard library. The formal checks use Lean 4.33.1 and the dependencies documented for each project.

The one-step results for A351871 are proved independently. The separate reduction of the orbit problem retains two hypotheses. For A140831, A092506, A143772 and A005590, the archived project checker verdicts concern the original statements. Additional results were verified directly in Lean. The A014577 entry studies finite factors of the regular paperfolding word. It is a standalone Lean development related to the sequence discussed in the linked pull request.

## Public discussions

- [A351871 · One-step bound](https://github.com/lefttosolve2/open-math-agents/pull/216707#issuecomment-7605357170)
- [A140831 · Prescribed offsets](https://github.com/lefttosolve2/open-math-agents/pull/7962#issuecomment-7627424765)
- [A092506 · Fixed totient gaps](https://github.com/lefttosolve2/open-math-agents/pull/7834#issuecomment-7655245235)
- [A143772 · Range by number of distinct prime factors](https://github.com/lefttosolve2/open-math-agents/pull/8248#issuecomment-7702847952)
- [A005590 · First occurrences and dyadic multiplicities of adjacent pairs](https://github.com/lefttosolve2/open-math-agents/pull/27204#issuecomment-7804722280)
- [A014577 · Finite Hamming spectra and sharp phase recovery](https://github.com/lefttosolve2/open-math-agents/pull/42641#issuecomment-8122366782)

The accompanying notes identify the earlier results and their authors. OpenAI Codex assisted with the derivations, formalizations and computational checks.
