# Undecidability of rational relaxation complexity in fixed dimension

Jae-Hwa Hong · [ORCID 0009-0000-2426-2695](https://orcid.org/0009-0000-2426-2695) · Preprint v1, 29 December 2026

[Read the paper (PDF)](Undecidability.pdf) · [Zenodo record](https://doi.org/10.5281/zenodo.25747669) · [Main theorem in Lean](main/lean/QJournal.lean) · [Facet form in Lean](facets/lean/FacetJournal.lean)

For a finite full-dimensional lattice-convex set X, the rational relaxation complexity rc_Q(X) is the least number of rational linear inequalities whose integer solutions are exactly X. Question 21 of [Averkov, Hojny and Schymura, Mathematical Programming 197 (2023), p. 1189](https://doi.org/10.1007/s10107-021-01754-8) asks whether rc_Q is computable in each fixed dimension d ≥ 4.

## Result

There is a d₀ such that rc_Q is not computable in any fixed dimension d ≥ d₀, even when the number of points is also fixed. The inputs that show this differ only in two points, which move in opposite directions along one coordinate axis. Every set in the family has lattice width one, and its minimum is one of two consecutive integers.

## Scope

- The value of d₀ is not determined. The least dimension of failure and the case d = 5 remain open.
- Dimension four is treated in a [separate preprint](https://doi.org/10.5281/zenodo.25721539), which gives an algorithm.
- The 78-dimensional example is a decidable illustration of the construction, with minima 8,192 and 8,193. It is not a bound on d₀.
- The question number refers to the journal version. The first arXiv version uses the same number for a different question.

## Contents

| Path | Contents |
|---|---|
| [Undecidability.pdf](Undecidability.pdf) | The paper, 16 pages |
| [main/](main/README.md) | LaTeX source, 148 Lean modules (46 of them from Hilbert10), verification scripts and records |
| [facets/](facets/README.md) | Six further Lean modules proving that the least number of inequalities equals the least number of facets |
| [example78/](example78/README.md) | Integer tables for the 78-dimensional example and their checkers |

The three directories hold the unpacked contents of `Undecidability-source-v1.zip`, `FacetBridge-v1.zip` and `Example78-v1.zip`. Each has its own `SHA256SUMS.txt`.

## Checking the proofs

Use Lean 4.35.0 and Python 3.11 or later. The Mathlib revision is pinned in `main/lake-manifest.json`. Start in the root of this repository. The two build directories must be new and lie outside it.

```sh
cd main
python -I -B check_release.py
lake exe cache get
lake env python -I -B verify.py ../../main-build --source . --jobs 2 --threads 2 --replayers 1
lake env python -I -B ../facets/verify_facets.py . ../../main-build ../../facet-build
```

The scripts compile every module with warnings treated as errors, replay it with `leanchecker`, and print the axioms of the listed theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur. These checks cover the Lean statements and their dependencies. They do not check the English text. See the [main guide](main/README.md) for the optional external checkers.

## Author contribution and use of AI tools

The author selected the research problem, designed the research methodology, reviewed and revised the proof strategy, and took part in the cross-checking.

OpenAI Codex was used extensively in developing and testing proof arguments, drafting and revising the manuscript, constructing examples, writing scripts, and formalizing proofs in Lean, including the facet supplement. Anthropic Claude and Google Gemini assisted in separate technical reviews of earlier drafts and their formal statements. Claude subsequently audited the facet supplement by rebuilding all the Lean modules from the deposited archives and deriving a separately written statement of the facet result. The author takes responsibility for the paper and its correspondence with the formal statements.

## Citation and licenses

Jae-Hwa Hong (2026). *Undecidability of rational relaxation complexity in fixed dimension*. Zenodo, preprint v1. [doi:10.5281/zenodo.25747669](https://doi.org/10.5281/zenodo.25747669).

Citation metadata is in [CITATION.cff](CITATION.cff). The original material is available under [CC BY 4.0](LICENSE). The files in `main/lean/Hilbert10` are unmodified files from Cameron Freer's [Hilbert's tenth problem in Lean](https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf) and remain under the [Apache License 2.0](main/third_party/Hilbert10/LICENSE). See [NOTICE](NOTICE).
