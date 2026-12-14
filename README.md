# Parity information in a rough cofactor and exact reconstruction thresholds

Lean 4 formalization of [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.24578849). **Partial**, intended for a single Palomar record. No submission has been made.

[Recovery from products](docs/products.md) proves both parts of Theorem 6.1 and removes all logarithms from the collision bound in Lemma 6.1. It also treats moving reflection centres. [Decision coefficients and smooth neighbours](docs/decisions.md) gives a joint finite error for the four model decisions and the necessity implication of Theorem 7.1.

[Three incomplete readings from a product sieve](docs/incomplete-readings.pdf) ([TeX](docs/incomplete-readings.tex)) gives a proposed extension of Theorem 7.2. The note separates the Lean lemmas from the remaining written argument.

[Findings](docs/findings.md) tracks the 14 printed results, proposed improvements and outstanding inputs. [Source index](docs/concordance.md) locates each statement in the PDF and TeX. The remaining work includes the signed sieve, the arithmetic cell laws and the sufficiency implication of the neighbouring-observation threshold.

## Verification

Use the [pinned Lean 4.37.0-rc2 toolchain](lean-toolchain) and [manifest](lake-manifest.json). With the comparator installed, run

```sh
lake build
lake comparator --paranoid --json
python3 scripts/axioms.py
python3 scripts/check_sources.py
python3 scripts/audit.py
python3 scripts/replay.py /path/to/Parity_Information_in_a_Rough_Cofactor_LaTeX.zip
```

[Challenge](Challenge.lean) contains 67 statements with deliberate proof holes. [Solution](Solution.lean) proves them using the [research library](RoughParity.lean). The [public axiom inventory](docs/axioms.json) covers 429 declarations. See [validation](docs/validation.json), [kernel reports](docs/comparator-report.json) and [local rendering](docs/rendering.json). The [independent checks](docs/audit.json) use the standard library of Python. [Source replay](docs/replay.json) executes the two programs in the digest-checked Zenodo archive and requires mpmath 1.3.0.

Code is under [Apache-2.0](LICENSE). The manuscript, statement headings and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared this development at the author’s request. See [NOTICE](NOTICE) and [file provenance](docs/reuse.json).
