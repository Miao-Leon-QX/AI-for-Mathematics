# First Occurrences and Dyadic Multiplicities of Adjacent Pairs in A005590

**Qixin Miao** · Structural characterization · Version 1.0.0 · Lean 4.33.1

[Technical note](docs/A005590_Technical_Note.pdf) · [Detailed argument](docs/Proof.md) · [Independent Lean source](proofs/A005590Mathlib.lean) · [Project source](proofs/oeis-a005590.lean) · [Verification record](evidence/verification.json)

## Main results

The signed Stern recurrence [A005590](https://oeis.org/A005590) has initial values $a(0)=0$, $a(1)=1$ and recursions $a(2n)=a(n)$, $a(2n+1)=a(n+1)-a(n)$. Put $V(n)=(a(n),a(n+1))$ and count starting indices $0\le n<2^k$. The final pair may use the endpoint $a(2^k)$.

* **Canonical representatives.** The pair $V(n)$ occurs for the first time precisely when $a(3n)=0$, equivalently when the binary expansion of $n$ avoids consecutive ones. The number of distinct pairs is $F_{k+2}$, with $F_0=0,F_1=1$.
* **Exact multiplicities.** If $(i,j)$ occurs, its count $C_{i,j}(k)$ has generating series $z^m/((1-z-z^2)(1-z^2)^d)$. The two integer parameters follow from a signed Euclidean descent. The coefficients at widths $m,m+1,m+2$ are $1,1,d+2$.
* **Sharp reconstruction.** The first occupied width and the count two widths later determine the whole sequence of dyadic counts. A family with arbitrarily late first occurrence proves that one width later is insufficient.
* **A transition at the diagonal.** For positive $i,j$, the counts of $(i+j,i)$ agree with those of $(i,-j)$ at every width if $j<i$. When $j\ge i$ the first series is the second multiplied by $z^2$. This is an equality of counting series, including when both vanish.

For example, the two positions 41 and 42 start different pairs, $(3,2)$ and $(2,-1)$. Their counts at widths 6 through 10 are both 1, 1, 5, 6 and 17. The proof establishes equality at every width.

## Relation to earlier work

Stephan's zero-set conjecture and its earlier proofs are credited in [Related work](docs/Related_Work.md). The present questions concern first occurrences, the image of the adjacent-pair map and the reconstruction of its multiplicities. The results are shared as a follow-up to [PR 27204](https://github.com/lefttosolve2/open-math-agents/pull/27204). No claim of absolute priority is made.

## Reproduction

All paths below are relative to this directory. The recorded checks used Linux x86_64, Lean 4.33.1 and prebuilt Mathlib dependencies at the revisions specified in [the verification record](evidence/verification.json). The input statements and package revisions are checked programmatically. A fresh installation requires network access and several gigabytes of free disk space.

### Numerical checks

Python 3.10 or later suffices. The scripts use only the standard library.

```bash
python3 examples.py
python3 examples.py --pair 2 -1 --width 12
python3 examples.py --pair 3 2 --width 12
```

The [survey](evidence/examples.json) compares the formula with direct enumeration through width 16. To reproduce the [sequence comparison](evidence/oeis-comparison.json), download the [OEIS table](https://oeis.org/A005590/b005590.txt) into this directory and run `python3 examples.py --oeis b005590.txt`. The external table is not redistributed.

### Project proof

Install [elan](https://lean-lang.org/install/), Git, GNU Bash, GNU timeout and Python 3.10+. On macOS with Homebrew, first run the following commands.

```bash
brew install bash coreutils
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
```

On Linux or after the macOS preparation, run

```bash
elan toolchain install leanprover/lean4:v4.33.1
python3 verify_lean.py
```

Use a dedicated work directory. The script copies the project proof into its own Open Math Agents checkout. On subsequent runs with a complete cache, use `python3 verify_lean.py --cached`. The [local checker verdict](evidence/official-verdict.json) concerns `OMA.solution` at the type of `OMA.S_oeis_a005590.main`. The [direct audit](evidence/axiom-audit.txt) covers 57 mathematical declarations and the project solution. Run times and temporary audit identifiers may change.

### Independent Mathlib proof

For the default work directory created above, run

```bash
source_file="$PWD/proofs/A005590Mathlib.lean"
(cd .lean-check/formal-conjectures && lake env lean -DwarningAsError=true -DautoImplicit=false "$source_file")
```

The standalone file imports only Mathlib. Its [57 axiom reports](evidence/mathlib-only-axioms.txt) agree with the corresponding project reports. Only `propext`, `Classical.choice` and `Quot.sound` occur. Use separate Lean invocations for the two sources since they define the same theorem names. A GitHub attachment ending in `.lean.txt` is the project proof. Restore the relative filename `proofs/oeis-a005590.lean` to use it with the script.

For integrity checks run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

OpenAI Codex assisted with derivation, formalization, testing and exposition. The project checker was run locally. No upstream merge or peer review of these results is implied.
