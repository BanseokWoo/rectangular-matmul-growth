# Research Process

## Roles and Review Status

I selected rectangular matrix multiplication as the research area and supervised an automated research workflow. AI agents, mainly OpenAI GPT-6.3 Astra together with Google Gemini 4 and Anthropic Claude models, proposed the specific problem, developed the mathematical proofs, drafted and revised the manuscript, and produced the formalization. Separate automated reviewers examined the proof of Theorem 1.1 and its supporting lemmas. A proof assistant's kernel checked a formal proof of the fourth-power formulation of Theorem 1.1 (Appendix A).

I reviewed the hypotheses and conclusion of Theorem 1.1, the main ideas of its proof, and the scope of the formal verification. I checked that the formal statement corresponds to the theorem. I have not independently verified every step of the proofs in this paper. The formal verification reported here does not cover the applications in Section 4, the window bounds in Section 6, or the bit-width estimates in Section 7. I take responsibility for the contents of this paper and welcome corrections.

This preprint has not undergone external human peer review.

## Problem Selection

The initial brief supplied starting references and verification criteria. It left the target inequality open. Multiple AI agents using the same underlying model searched the literature and proposed candidate targets. The first proposed upper bound followed from a stronger theorem of Uznański. A second target was set aside when several key steps followed readily from known estimates. The work then shifted from pursuing upper bounds to asking how small the Frobenius growth factor of a short real bilinear formula can be. R3 is a working label for this result.

## What the theorem says

For real formulas multiplying an $m \times n$ matrix by an $n \times w$ matrix, Theorem 1.1 of the [paper](R3.pdf) gives a quantitative lower bound. For $2 \le w \le \min(m,n)$ and length $r \ge mn$, the growth factor divided by $mnw$ diverges as $w$ grows without bound, $r/(mn)$ tends to one, and the relative Frobenius residual tends to zero. Actual floating-point roundoff is a separate question.

## Checking the argument

Separate AI sessions checked for counterexamples, earlier results, constants, and assumptions. The target statement was fixed before the formal proof began.

The main text proves Theorem 1.1 with constant $3/10$ alongside the general window theorem and exact finite estimates using the paper's analytic cutoffs. The [formal proof](lean/R3ThreeTenths.lean) verifies the fourth-power form of Theorem 1.1 with constant $3/10$ through a separate Lean route with its own regime split at $y = 15/2$, window choice $k = \lfloor 2y/5 \rfloor$, and explicit rational constants. Appendix A explains the correspondence with the main inequality.

Section 6 supplies the general cyclic-window bound and the exact finite-width bound on paper, and Section 7 derives the weighted perturbation-budget bound for exact linear maps with independent relative perturbation boxes at the products using the biased-endpoint argument from the proof of Liu Proposition 3, with no claim about physical floating-point rounding.

## What readers can verify

Following the [verification instructions](VERIFY.md), run `make verify` to build and replay all three modules. The primary declaration is `R3ThreeTenths.target`. Readers must assess the correspondence with the paper, the corollaries, and the literature comparisons separately. The checks establish no claim of priority.
