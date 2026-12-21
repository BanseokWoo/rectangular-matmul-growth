# Checking the result

The primary declaration for Theorem 1.1 is `R3ThreeTenths.target : R3ThreeTenths.target_prop` in [lean/R3ThreeTenths.lean](lean/R3ThreeTenths.lean#L788). Its [statement](lean/R3ThreeTenths.lean#L5-L32) encodes the $3/10$ inequality. [lean/R3.lean](lean/R3.lean) supplies reusable lemmas and retains `Candidate.target : target_prop` for the earlier $1/128$ bound.

## Prerequisites

- `elan` with Lean 4.33.1 pinned by the repository toolchain file
- Mathlib at the revision recorded in `lean/lake-manifest.json`
- `make`
- Tectonic and Python 3.10+

## Commands

Run these targets from the repository root.

- `make cache` performs an optional Mathlib cache download and requires Internet access on the first download.
- `make verify` builds `R3`, `R3ThreeTenths`, and `Sanity`, runs `leanchecker` separately on all three modules, and then runs `python3 tools/axioms.py`. Kernel replay and axiom checks also run on cached builds. Python 3.10+ is required.
- `make check` runs Tectonic and `python3` to check the PDF build and local source integrity.

## Statement checks

[lean/Sanity.lean](lean/Sanity.lean) imports `R3ThreeTenths`. Here `e` is the squared Frobenius residual and `g` is the Frobenius growth factor.

- `statement_eq` proves by `rfl` that the helper definitions reproduce `R3ThreeTenths.target_prop`, and `paper_constant` checks that the fourth-power coefficient for 3/10 is 81.
- `classical_e` and `classical_g` verify that the classical formula for arbitrary `m`, `n`, and `w` has length `mnw`, `e = 0`, and `g = mnw`, while `classical_assumptions` checks the hypotheses when `2 ≤ w ≤ min(m, n)`.
- `strassen_entry` checks all 64 coefficients of the Strassen formula, and `strassen_e` verifies `e = 0` for seven products.
- `missing_e` verifies that omitting any single classical term gives squared residual 1.
- `mutation_false` shows that replacing 3/10 by 2 makes the statement false for the classical 2 × 2 formula.

## Axioms and scope

Both `Candidate.target` and `R3ThreeTenths.target` must report exactly `propext`, `Classical.choice`, and `Quot.sound`. The script checks each of the 12 theorems in `Sanity` and rejects any axiom outside this set.

The checker verifies that the compiled Lean declarations typecheck under those axioms. It does not check whether `target_prop` or `R3ThreeTenths.target_prop` matches the informal mathematical statements in the paper, and it does not verify the LaTeX source, the Makefile, or the Python scripts.

Appendix A and the [proof map](PROOF_MAP.md) compare the two arguments. The Lean proof has a separate choice of window and cutoff. With $D=mn$, $E$ the squared Frobenius residual and $H=D+(r-D)w^2+wE$, its conclusion under $16E\le Dw$ is $81D^5w^6\le10000H\Gamma^4$. The general and exact estimates in Section 6, the bit-width comparison in Section 7, all corollaries, and literature and novelty claims are outside the scope of `make verify`.
