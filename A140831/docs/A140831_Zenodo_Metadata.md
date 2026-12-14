# Zenodo Deposit Metadata

| Field | Entry |
| --- | --- |
| Resource type | Software |
| Title | Prime-Power Inversions at Finitely Many Prescribed Offsets in OEIS A140831 |
| Creator type | Person |
| Given names | Qixin |
| Family name | Miao |
| ORCID | [0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) |
| Version | 1.0.0 |
| Language | English |
| Keywords | OEIS A140831, prime-power inversions, Chinese remainder theorem, Lean 4, formal verification, Python, AI-assisted mathematics |
| Publication date | Date on which this archive is first made publicly available. |
| Files | `A140831_Zenodo_v1.0.0.zip` is the complete distribution. `A140831_Technical_Note.pdf` can also be uploaded for direct reading. |
| License | Confirm the license to grant for the deposited materials in the Zenodo license field. |
| File visibility | Public for an open research release. |

## Record description

This software archive presents a Lean 4 formalization of a finite-offset theorem for prime-power inversions in OEIS A140831. For every finite set S of nonnegative offsets, there is a positive modulus M and a residue a such that, for every positive starting point n congruent to a modulo M, each integer n + i with i in S has a prime-power inversion. Consecutive offset sets give runs of every prescribed length beyond any given bound. The two-term case recovers the original adjacent-pair conjecture.

The construction assigns a fresh pair of primes to each offset. A square divisor for the smaller prime and an exact first power for the larger prime certify an inversion at that position. Induction and the Chinese remainder theorem combine the constraints while preserving the offsets already treated. The recorded proof by Denyven uses fixed prime pairs in one explicit progression for the adjacent-pair case. The contribution of this archive is the general construction for arbitrary finite offset sets and its formal verification.

The archive contains the Lean source, a technical note, Python programs for generating exact-arithmetic examples and rerunning the Lean verification, pinned dependency revisions, and the resulting verification records. The project checker was run locally with Lean 4.33.1 and accepted the exact original Left to Solve target. A separate Lean check verified the finite-offset and run theorems together with consecutive and nonconsecutive examples. OpenAI Codex assisted with the derivation, formalization, implementation, and preparation of the archive.

## Related works

For the following entries, select the identifier scheme **URL** and the relation **References**.

| Role | Identifier |
| --- | --- |
| Sequence definition and Mike Jones's adjacent-pair conjecture | [OEIS A140831](https://oeis.org/A140831) |
| Recorded Lean proof by Denyven | [Left to Solve PR #7962](https://github.com/lefttosolve2/open-math-agents/pull/7962) |
| Public posting of the finite-offset theorem by Qixin Miao under `Miao-Leon-QX` | [GitHub comment and Lean attachment](https://github.com/lefttosolve2/open-math-agents/pull/7962#issuecomment-7627424765) |
| Exact Lean target and platform result | [Left to Solve A140831](https://lefttosolve.com/p/oeis-a140831) |

## Deposit procedure

1. Sign in, open a **New upload**, select **Software**, and upload the distribution ZIP and optional standalone note. [Zenodo new upload](https://zenodo.org/uploads/new)
2. Enter the title, creator, ORCID, and version. Paste the three paragraphs under **Record description** into **Description**. Add the keywords and related URLs, then confirm the license and visibility. [Zenodo deposit instructions](https://help.zenodo.org/docs/deposit/create-new-upload/)
3. Use **Save draft** and **Preview** to review the files and metadata. Zenodo registers an assigned DOI when the record is published. Cite the version-specific DOI when referring to this distribution. [Reserve a DOI](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/)
