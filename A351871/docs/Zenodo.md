# Zenodo Deposit Information

| Field | Entry |
|---|---|
| Resource type | Software |
| Title | AI for Math: Lean-Verified Proofs and Python Explorations |
| Creator | Qixin Miao. Enter **Qixin** as the given name and **Miao** as the family name. |
| ORCID | [0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) |
| Version | 0.1.0 |
| Keywords | AI-assisted mathematics, Lean 4, formal verification, Python, number theory, integer sequences, OEIS A351871 |
| Deposit files | `AI_for_Math_v0.1.0.zip`. The proof note is included in the archive and may also be deposited separately as `A351871_Proof_Notes.pdf` for direct viewing. |
| License | Select the license for the software and accompanying documentation before publication. Use the same license information in the record and in the deposited files. |

## Record description

This collection documents AI-assisted mathematical derivations through executable Python examples, Lean 4 source, and reproducible verification records. Version 0.1.0 addresses the greatest common divisor recurrence of OEIS A351871. For distinct positive inputs m < M, set g = gcd(m, M) and z = g + (m + M)/g. When g ≥ 2, the identity g(M + 1 − z) = (g − 2)(M − g) + (M − m − g) expresses the scaled difference from M + 1 as a sum of two nonnegative terms. It follows that z ≤ M + 1 and that z exceeds M exactly when the inputs are consecutive even integers, in which case z = M + 1. The identity, the sharp bound and its equality criterion, and the preservation of every common odd upper bound are verified as named Lean theorems. A definitional equality establishes agreement with the Left to Solve recurrence.

The archive preserves the original conditional reduction of the bounded-return problem for positive initial pairs with at least one even entry, together with the verdict produced by a pinned revision of the Left to Solve checker. It includes worked examples, exhaustive checks for inputs through 100, and instructions for rerunning the formal verification. The proof note attributes the earlier derivation of the odd upper bound and the separate recurrent-coprimality result to Kishan Bagaria. It identifies the contribution of this record as the explicit signed identity and its equality-case formalization. The reduction leaves two bounded-return hypotheses to be proved.

## Deposit and versioning

1. Create a **New upload**, choose **Software**, and upload the ZIP. Enter the creator name and ORCID above, then paste the text under **Record description** into the description field. A draft DOI can be reserved before replacing the draft archive with a copy that contains the DOI in `CITATION.cff`. [Create a new upload](https://help.zenodo.org/docs/deposit/create-new-upload/)
2. Review the deposited files, creator metadata, version, and license before publication. The draft can accommodate additional proofs before the first release.
3. To add proofs after publication, use **New version** from the record page and deposit the updated archive. Cite the version-specific DOI for the proofs and verification records of a particular release. Use the concept DOI to refer to the collection across versions. [Manage versions](https://help.zenodo.org/docs/deposit/manage-versions/) · [DOI versioning](https://support.zenodo.org/help/en-gb/1-upload-deposit/97-what-is-doi-versioning)

## Related resources

- Qixin Miao (`Miao-Leon-QX`), supplementary derivation and original Lean attachment. [Public comment](https://github.com/lefttosolve2/open-math-agents/pull/216707#issuecomment-7605357170)
- Kishan Bagaria, prior formal development of A351871. [PR #216707](https://github.com/lefttosolve2/open-math-agents/pull/216707)
- The recurrence and conjecture. [OEIS A351871](https://oeis.org/A351871) · [Left to Solve](https://lefttosolve.com/p/oeis-a351871)
