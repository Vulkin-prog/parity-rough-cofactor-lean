# Source concordance

Brice Pouly, [Parity information in a rough cofactor and exact reconstruction thresholds](https://doi.org/10.5281/zenodo.24578849). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 14 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Parity_Information_in_a_Rough_Cofactor.pdf`


### `Parity_Information_in_a_Rough_Cofactor_sources/sections/01_introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 62–77 | `Prediction and reconstruction` |
| Corollary 1.2 | 2 | 90–106 | `The cofactor alone` |

### `Parity_Information_in_a_Rough_Cofactor_sources/sections/02_transition.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 2.1 | 4 | 66–97 | `Aggregate comparison with the local model` |
| Lemma 2.2 | 6 | 182–193 | `Dispersion on one band` |

### `Parity_Information_in_a_Rough_Cofactor_sources/sections/03_cells.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 3.1 | 8 | 26–41 | `First-order signed cell law` |
| Lemma 3.1 | 9 | 70–89 | `Comparison for lists with a prescribed least member` |
| Theorem 3.2 | 12 | 304–327 | `Decision corrections` |

### `Parity_Information_in_a_Rough_Cofactor_sources/sections/04_signs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 4.1 | 13 | 12–24 | `prop:signs` |

### `Parity_Information_in_a_Rough_Cofactor_sources/sections/05_residues.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 5.1 | 14 | 8–13 | `prop:residues` |

### `Parity_Information_in_a_Rough_Cofactor_sources/sections/06_products.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 6.1 | 15 | 13–19 | `Reconstruction from products` |
| Lemma 6.1 | 16 | 79–91 | `Collision count with a bound on the removed factor` |

### `Parity_Information_in_a_Rough_Cofactor_sources/sections/07_neighbours.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 7.1 | 17 | 10–21 | `The subpolynomial cutoff` |
| Lemma 7.1 | 18 | 28–39 | `Liouville in progressions with divisor weights` |
| Theorem 7.2 | 19 | 167–175 | `Three incomplete readings` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
