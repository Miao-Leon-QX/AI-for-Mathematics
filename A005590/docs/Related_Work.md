# Scope and prior work

**Qixin Miao** · Search snapshot, 16 December 2026

1. [OEIS A005590](https://oeis.org/A005590) gives the recurrence, a generating function for the single sequence indexed by the integer argument, and the zero-set question recorded by Ralf Stephan in 2003. The [1984 abstract of Bruce Reznick, reproduced with his 1991 letter](https://oeis.org/A005590/a005590.png), addresses sign, growth and associated sums. The series used here counts the occurrences of one specified signed pair, with the width as exponent.
2. [Loning's TrureTuring treatment](https://www.trureturing.org/research/oeis-a005590-zero-set-fibbinary-characterization/) uses an adjacent-value invariant and identifies the zero set. The change to adjacent data and the zero-set equivalence are prior work.
3. [Open Math Agents PR 4253](https://github.com/lefttosolve2/open-math-agents/pull/4253) supplies the project statement by @rabdelaal. [PR 27204](https://github.com/lefttosolve2/open-math-agents/pull/27204) by @connoranderson proves the zero-set characterization and counts zeros and fibbinary indices in dyadic prefixes. The Fibonacci enumeration of fibbinary words is classical. The present note proves their bijection with distinct signed adjacent pairs.
4. The comparison also included [PR 65496](https://github.com/lefttosolve2/open-math-agents/pull/65496), [PR 142430](https://github.com/lefttosolve2/open-math-agents/pull/142430), [the A005590 portion of batch PR 229911](https://github.com/lefttosolve2/open-math-agents/pull/229911) and [the pinned project proof](https://github.com/lefttosolve2/open-math-agents/blob/f36d127198e8a275491364639c32efa3877da749/proofs/oeis-a005590.lean).
5. The [source table](https://oeis.org/A005590/b005590.txt) attributed to T. D. Noe is used only for numerical comparison. [OEIS A003714](https://oeis.org/A003714) lists the fibbinary indices.

## Contribution assessed

The comparison concerns the first-visit equivalence, the complete signed-pair occurrence criterion, the profile with parameters determined by Euclidean descent, its sharp reconstruction theorem and the diagonal transition. No equivalent formulation of this collection was located in the sources reviewed. The searches included GitHub issue and pull request text for A005590, as well as web searches combining the identifier with adjacent pairs, distinct pairs, multiplicity, dyadic counts, first occurrences and Reznick. Indexing can miss relevant manuscripts and differently worded results. No universal priority claim is intended.

The local project verdict checks the original zero-set statement. The additional theorems are checked by Lean in both source variants. The manuscript and programs were prepared with assistance from OpenAI Codex.
